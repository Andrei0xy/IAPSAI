"""Build a Markdown preview of the collector's problems.jsonl using only Python."""
import argparse
import hashlib
import json
import tempfile
from collections import Counter
from pathlib import Path
from urllib.parse import quote


def rows(path):
    with path.open(encoding="utf-8-sig") as stream:
        for line, raw in enumerate(stream, 1):
            try:
                row = json.loads(raw)
            except json.JSONDecodeError as error:
                raise ValueError(f"{path.name}, line {line}: {error.msg}") from error
            if not isinstance(row, dict):
                raise ValueError(f"{path.name}, line {line}: expected a JSON object")
            yield line, row


def reference_key(row):
    if row.get("url") and row.get("ordinal") is not None:
        return row["url"], row["ordinal"]
    return row.get("problem_id")


def load_references(path):
    references = {}
    if path:
        for line, row in rows(path):
            key = reference_key(row)
            statement = row.get("statement")
            if not key or not isinstance(statement, str) or not statement.strip():
                raise ValueError(f"{path.name}, line {line}: missing problem identifier or statement")
            if key in references:
                raise ValueError(f"{path.name}, line {line}: duplicate reference")
            references[key] = (line, statement)
        if not references:
            raise ValueError(f"{path.name}: empty reference file")
    return references


def preview(path, output, reference=None):
    references = load_references(reference)
    compared = set()
    differences = 0
    documents = path.with_name("documents.jsonl")
    expected = Counter()
    pdfs = {}
    if documents.is_file():
        for line, doc in rows(documents):
            source = doc.get("source_id")
            count = doc.get("candidate_count")
            if not source or not isinstance(count, int) or count < 0:
                raise ValueError(f"documents.jsonl, line {line}: check source_id and candidate_count")
            expected[source] += count
            pdfs[source] = (line, doc.get("raw_path", "").replace("\\", "/"))

    counts = Counter()
    seen = {}
    problems = warnings = checked = failures = 0
    output.write("# Problem review\n\n")
    for line, row in rows(path):
        source = row.get("source_id")
        statement = row.get("statement")
        if not isinstance(statement, str) or not statement.strip():
            raise ValueError(f"{path.name}, line {line}: missing or empty statement")
        problems += 1
        counts[source] += 1
        first = row.get("first_page", 1)
        last = row.get("last_page", first)
        pages = f"p. {first}" if first == last else f"pp. {first}–{last}"
        _, local_pdf = pdfs.get(source, (None, ""))
        url = row.get("url") or ""
        if local_pdf and (path.parent / local_pdf).is_file():
            url = quote(local_pdf)
        elif not url.startswith(("https://", "http://")):
            url = ""
        if url:
            pages = f"[PDF · {pages}](<{url.split('#')[0]}#page={first}>)"
        label = " ".join((row.get("label") or "").split())
        heading = f"{label} · " if label and not statement.lstrip().startswith(label) else ""
        output.write(f"## {heading}Line {line} · {pages}\n\n")

        # Match the collector's hash, but display the original decoded LaTeX.
        normalized = " ".join(statement.split())
        digest = hashlib.sha256(normalized.encode("utf-8")).hexdigest()
        notes = list(row.get("ocr_warnings") or [])
        if row.get("label") == normalized.rstrip(".:)"):
            notes.append("This row contains only a problem heading.")
        if "text_sha256" in row:
            checked += 1
            if digest != row["text_sha256"]:
                notes.append("The statement differs from its stored text_sha256.")
                failures += 1
        if digest in seen:
            notes.append(f"Same whitespace-normalized text as line {seen[digest]}.")
        else:
            seen[digest] = line
        comparison = ""
        key = reference_key(row)
        if key in references:
            ref_line, ref_statement = references[key]
            compared.add(key)
            if normalized != " ".join(ref_statement.split()):
                notes.append(f"Statement differs from reference line {ref_line}. Compare both versions below.")
                comparison = f"**Reference line {ref_line}**\n\n{ref_statement}\n\n"
                differences += 1
            else:
                output.write(f"> Matches reference line {ref_line} after whitespace normalization.\n\n")
        if notes:
            warnings += 1
            for note in notes:
                output.write(f"> **Review** {note}\n\n")
        output.write(statement + "\n\n" + comparison)

    if documents.is_file():
        for source in dict.fromkeys([*expected, *counts]):
            if counts[source] != expected[source] or source not in expected:
                failures += 1
                doc_line = pdfs.get(source, ("missing", ""))[0]
                output.write(f"> **Check documents.jsonl row {doc_line}** · Source `{source}` · "
                             f"{counts[source]} problems found, {expected[source]} recorded.\n\n")
    errors = path.with_name("errors.jsonl")
    if errors.is_file():
        total_errors = sum(1 for _ in rows(errors))
        if total_errors:
            output.write(f"> **Extraction errors** Review errors.jsonl ({total_errors}).\n\n")
            print(f"Check errors.jsonl ({total_errors}).")
    if not problems:
        output.write("No statements to preview. Check documents.jsonl and errors.jsonl.\n")
    missing = references.keys() - compared
    for key in missing:
        ref_line, _ = references[key]
        output.write(f"> **Missing** No problem found for reference line {ref_line}.\n\n")
    if references:
        print(f"Reference rows found ({len(compared)}/{len(references)}) | "
              f"Different statements ({differences}) | Missing ({len(missing)})")
    print(f"Statements ({problems}) | Hashes checked ({checked}) | Flagged rows ({warnings}) | "
          f"Hash or count discrepancies ({failures})")
    return 1 if failures or differences or missing or not problems else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="Collector output folder or problems.jsonl")
    parser.add_argument("--reference", type=Path, help="Compare selected statements with a checked JSONL file by URL and ordinal.")
    args = parser.parse_args()
    path = args.input / "problems.jsonl" if args.input.is_dir() else args.input
    target = path.with_name("preview.md")
    if path.resolve() == target.resolve() or (args.reference and args.reference.resolve() == target.resolve()):
        parser.error("Use JSONL files as inputs. preview.md is the output.")
    if args.reference and args.reference.resolve() == path.resolve():
        parser.error("The reference must be a separate, checked file.")
    try:
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            staged = Path(tmp) / target.name
            with staged.open("w", encoding="utf-8") as output:
                status = preview(path, output, args.reference)
            staged.replace(target)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Could not create preview: {error}\n")
    print(f"Open {target} in VS Code and press Ctrl+Shift+V.")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
