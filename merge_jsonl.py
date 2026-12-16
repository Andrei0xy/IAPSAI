import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile


def reject_duplicate_keys(pairs):
    record = {}
    for key, value in pairs:
        if key in record:
            raise ValueError(f"duplicate JSON key {key!r}")
        record[key] = value
    return record


def read_rows(path):
    with path.open(encoding="utf-8-sig") as src:
        for i, line in enumerate(src, 1):
            if not line.strip():
                continue
            where = f"{path}, line {i}"
            try:
                row = json.loads(line, object_pairs_hook=reject_duplicate_keys,
                                 parse_constant=reject_constant)
            except ValueError as exc:
                raise ValueError(f"{where}: {exc}") from exc
            if not isinstance(row, dict):
                raise ValueError(f"{where}: expected a JSON object")
            for key in ("problem_id", "statement"):
                if not isinstance(row.get(key), str) or not row[key].strip():
                    raise ValueError(f"{where}: missing or empty {key}")
            yield where, row, line.rstrip("\r\n")


def reject_constant(token):
    raise ValueError(f"invalid JSON number {token}")


def write_rows(first, local, out):
    ids, statements = {}, {}
    counts = [0, 0]
    skipped = repeated = stale = 0
    for index, path in enumerate((first, local)):
        for where, row, line in read_rows(path):
            ident = row["problem_id"]
            canonical = json.dumps(row, sort_keys=True, allow_nan=False)
            fingerprint = hashlib.sha256(canonical.encode()).digest()
            if ident in ids:
                previous, original = ids[ident]
                if original != fingerprint:
                    raise ValueError(f"{ident} differs between {previous} and {where}. "
                                     "Choose which version to keep before merging.")
                if index == 0:
                    raise ValueError(f"{ident} was already duplicated in {first} at {previous} and {where}")
                skipped += 1
                continue
            ids[ident] = (where, fingerprint)
            text_hash = hashlib.sha256(" ".join(row["statement"].split()).encode("utf-8")).hexdigest()
            if "text_sha256" in row and row["text_sha256"] != text_hash:
                stale += 1
                print(f"Check text_sha256 at {where}. The stored value was preserved.")
            if text_hash in statements:
                repeated += 1
                print(f"Same statement with different IDs at {statements[text_hash]} and {where}. Kept both.")
            statements.setdefault(text_hash, where)
            out.write(line + "\n")
            counts[index] += 1
    return counts, skipped, repeated, stale


def merge(first, local, target=None):
    first, local = Path(first), Path(local)
    in_place = target is None
    target = first if in_place else Path(target)
    if first.samefile(local):
        raise ValueError("Both inputs point to the same file.")
    if not in_place and target.exists():
        raise FileExistsError(f"Output already exists: {target}. Choose a new name.")
    if target.with_name("documents.jsonl").exists():
        raise ValueError("This folder contains a collector document index. "
                         "Use -o merged/problems.jsonl in a separate folder to avoid mismatched counts.")
    target.parent.mkdir(parents=True, exist_ok=True)
    backup = None
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        tmp = Path(temp) / "merged.jsonl"
        with tmp.open("w", encoding="utf-8", newline="\n") as out:
            counts, skipped, repeated, stale = write_rows(first, local, out)
        print(f"Original: {counts[0]} | Added: {counts[1]} | Identical repeats skipped: {skipped} | "
              f"Total: {sum(counts)}")
        if repeated or stale:
            print(f"Repeated text: {repeated} | Stale hashes: {stale}")
        if in_place:
            if not counts[1]:
                print("No changes to the first file.")
                return
            with tempfile.NamedTemporaryFile(dir=first.parent, prefix=first.name + ".",
                                             suffix=".bak", delete=False) as copy:
                backup = Path(copy.name)
                with first.open("rb") as src:
                    shutil.copyfileobj(src, copy)
            print(f"Backup: {backup}")
            os.replace(tmp, first)
        else:
            with tmp.open("rb") as src, target.open("xb") as dest:
                try:
                    shutil.copyfileobj(src, dest)
                    dest.flush()
                except BaseException:
                    dest.close()
                    target.unlink(missing_ok=True)
                    raise
    print(f"Saved: {target}")


def main():
    parser = argparse.ArgumentParser(description="Append local olympiad problems to an earlier JSONL export.")
    parser.add_argument("first", type=Path, help="Original problems JSONL")
    parser.add_argument("local", type=Path, help="Local problems JSONL to append")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("-o", "--output", type=Path, help="Create a new standalone JSONL file")
    mode.add_argument("--in-place", action="store_true", help="Back up and replace the first standalone JSONL")
    args = parser.parse_args()
    try:
        merge(args.first, args.local, args.output)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Merge stopped: {exc}\n")


if __name__ == "__main__":
    main()
