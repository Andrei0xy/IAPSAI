"""Colectează și curăță PDF-uri de olimpiadă. Rulează cu --help."""
import argparse
import csv
import hashlib
import json
import lzma
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import zipfile
import zlib
from dataclasses import dataclass, replace
from functools import cache
from html.parser import HTMLParser
from pathlib import Path
from statistics import median
from urllib.parse import urldefrag, urljoin, urlsplit
from urllib.error import HTTPError
from urllib.request import urlopen

FIELDS = ["url", "source_page", "competition", "subject", "school_year",
          "stage", "grades", "round_type", "language", "document_type"]
POINTS = r"[0-9]+(?:[,.][0-9]+)?[ \t]*"
SCORE = rf"\([ \t]*{POINTS}(?:(?:de[ \t]+)?puncte?|p\.?)[ \t]*\)"
# A separate table cell can put "22p" before the title on the same row.
TITLE = (rf"(?:(?:{POINTS}p\.?|{SCORE})[ \t]+)?"
         r"(?P<label>problema[ \t]+[0-9]+|subiectul[ \t]+(?:[IVXLCDM]+|[0-9]+))")
MARKER = re.compile(rf"^[ \t]*{TITLE}(?=[ \t\r.:)–—-]|$)", re.I | re.M)
ORDERED_HEADING = re.compile(rf"{TITLE}\s*[.:)]?\s*(?:{SCORE})?", re.I)
SUBPART_SCORE = re.compile(rf"^[ \t]*{SCORE}[ \t]*(?=[a-z][.)])", re.I | re.M)
NAMED_FOOTER = re.compile(
    r"(?im)^[ \t]*(?:timp(?:ul)? de lucru[ \t]*:[ \t]*(?:\d+|trei) or[ăae]\b"
    r"|etapa (?:local[ăa]|jude[țţt]ean[ăa]|na[țţt]ional[ăa]) ONM[ \t]*[-–—])"
)
# Only try short numeric headings when the document has no named headings.
# Do not split dates, decimal numbers or dotted continuations such as "1.25".
NUMERIC_MARKER = re.compile(
    r"(?m)^[ \t]*([1-9]\d?)[ \t]*[.)](?=\s|[A-ZĂÂÎȘȚŞŢ]|[a-z][.)]|$)"
)
EXAM_FOOTER = re.compile(
    r"(?im)^[ \t]*(?:not[ăa][ \t]*:?\s*)?(?:1[ \t]*[.)]\s*)?"
    r"toate\s+subiectele\s+sunt\s+obligatorii\b"
)
LIMIT = 40 * 1024 * 1024
INLINE_SCORE = re.compile(rf"[ \t]*{SCORE}", re.I)
# Only recognize a complete source line at the end of a question.
_NAME = r"[A-ZĂÂÎȘȚ][a-zăâîșț]+(?:-[A-ZĂÂÎȘȚ][a-zăâîșț]+)*"
_BYLINE = rf"{_NAME}(?: (?:și )?{_NAME})+, {_NAME}"
CREDIT = re.compile(
    rf"Gazeta Matematică(?: \d{{1,2}}/\d{{4}}(?: \(Supliment\))?)?|"
    rf"Manual Matematică, clasa a [IVX]+-a|{_BYLINE}(?:, {_BYLINE})*|[A-ZĂÂÎȘȚ]\. {_NAME}"
)


def question_text(pages):
    """Keep instructions in documents.jsonl, out of the list of question numbers."""
    joined = "\f\n".join(pages)
    # The same sentence often appears in the header, before the first question.
    named = list(MARKER.finditer(joined))
    if named:
        footer = NAMED_FOOTER.search(joined, max(named[-1].end(), joined.rfind("\f") + 1))
        return joined[:footer.start()] if footer else joined
    first = NUMERIC_MARKER.search(joined)
    if first:
        for footer in EXAM_FOOTER.finditer(joined, max(first.end(), joined.rfind("\f") + 1)):
            if not has_later_question(joined[footer.end():], footer[0]):
                return joined[:footer.start()]
    return joined


def has_later_question(text, instruction):
    """A repeated instruction above the next page's questions is a header."""
    numbered_note = bool(re.search(r"1[ \t]*[.)]", instruction))
    for marker in NUMERIC_MARKER.finditer(text):
        if not numbered_note or INLINE_SCORE.match(text, marker.end()):
            return True
    return False


def credit_line(text):
    line = " ".join(clean(text).split())
    return line if CREDIT.fullmatch(line) else None


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.hrefs = []

    def handle_starttag(self, tag, attrs):
        href = dict(attrs).get("href")
        if tag == "a" and href:
            self.hrefs.append(href)


def fetch(url):
    if urlsplit(url).scheme not in {"http", "https"}:
        raise ValueError("Se acceptă URL-uri HTTP(S).")
    time.sleep(0.5)
    for attempt in range(3):
        try:
            with urlopen(url, timeout=40) as response:
                data = response.read(LIMIT + 1)
                if len(data) > LIMIT:
                    raise ValueError("Fișierul depășește limita de 40 MiB.")
                return data, response.headers.get_content_charset() or "utf-8", response.url
        except HTTPError as error:
            retryable = error.code in {500, 502, 503, 504}
            if not retryable or attempt == 2:
                raise
            error.close()
            time.sleep(2 ** attempt)


def discover(url, manifest):
    data, charset, final_url = fetch(url)
    parser = Links()
    parser.feed(data.decode(charset, errors="replace"))
    urls = sorted({
        urldefrag(urljoin(final_url, href)).url for href in parser.hrefs
        if urlsplit(urljoin(final_url, href)).scheme in {"http", "https"}
        and urlsplit(href).path.lower().endswith(".pdf")
    })
    with manifest.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=["url"])
        writer.writeheader()
        for pdf_url in urls:
            writer.writerow({"url": pdf_url})
    print(f"{len(urls)} linkuri PDF candidate în {manifest}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def statement_hash(statement):
    return digest(" ".join(statement.split()).encode("utf-8"))


def clean(text):
    text = unicodedata.normalize("NFC", text).translate(
        str.maketrans("şţŞŢ", "șțȘȚ")
    )
    return "\n".join(line.rstrip() for line in text.splitlines()).strip("\n")


def metadata_from_pdf(pages):
    """Citește metadatele disponibile în antetul primei pagini."""
    header = "\n".join(pages[0].splitlines()[:30]) if pages else ""
    first_problem = MARKER.search(header)
    if first_problem:
        header = header[:first_problem.start()]
    folded = "".join(
        char for char in unicodedata.normalize("NFD", header.lower())
        if not unicodedata.combining(char)
    )
    folded = re.sub(r"[ \t]+", " ", folded)
    metadata = {}
    title = re.search(r"(?im)^[ \t]*(olimpiada[^\n]+)", header)
    if title:
        metadata["competition"] = " ".join(title[1].split())
        subjects = {"matematica": "matematică", "fizica": "fizică", "chimie": "chimie",
                    "biologie": "biologie", "informatica": "informatică"}
        subject = re.search(r"(?m)^ *olimpiada[^\n]*\b(" + "|".join(subjects) + r")\b", folded)
        if subject:
            metadata["subject"] = subjects[subject[1]]

    stages = {"locala": "locală", "judeteana": "județeană", "nationala": "națională"}
    stage = re.search(r"\betapa\s+(locala|judeteana|nationala)\b", folded)
    if stage:
        metadata["stage"] = stages[stage[1]]

    roman = "i ii iii iv v vi vii viii ix x xi xii".split()
    grade = re.search(r"(?m)^ *clasa +(?:a +)?([ivx]+|[0-9]+)(?= *[-–—]| *$)", folded)
    if grade:
        value = grade[1]
        if value in roman:
            metadata["grades"] = str(roman.index(value) + 1)
        elif value.isdecimal() and 1 <= int(value) <= 12:
            metadata["grades"] = str(int(value))

    school_year = re.search(r"\b(20[0-9]{2}) *[-–—/] *(20[0-9]{2})\b", folded)
    months = ("ianuarie februarie martie aprilie mai iunie iulie august "
              "septembrie octombrie noiembrie decembrie").split()
    date = re.search(r"\b(" + "|".join(months) + r") +(20[0-9]{2})\b", folded)
    if school_year and int(school_year[2]) == int(school_year[1]) + 1:
        metadata["school_year"] = f"{school_year[1]}-{school_year[2]}"
    elif date:
        year = int(date[2])
        start = year if date[1] in months[8:] else year - 1
        metadata["school_year"] = f"{start}-{start + 1}"

    probes = {"scrisa": "scrisă", "teoretica": "teoretică", "practica": "practică",
              "experimentala": "experimentală", "de baraj": "baraj"}
    probe = re.search(r"\bproba +(" + "|".join(probes) + r")\b", folded)
    if probe:
        metadata["round_type"] = probes[probe[1]]
    if re.search(r"(?m)^ *barem\b", folded):
        metadata["document_type"] = "barem"
    elif re.search(r"(?m)^ *subiect(?:e)? *$", folded):
        metadata["document_type"] = "subiect"
    if (re.search(r"\b(?:toate subiectele sunt obligatorii|timpul de lucru|barem de evaluare)\b", folded)
            or (pages and re.search(r"(?im)^[ \t]*timp de lucru\s*:", pages[-1]))):
        metadata["language"] = "ro"
    return metadata


def run_command(*args):
    return subprocess.run(args, check=True, capture_output=True, timeout=300).stdout


def split_digit_span(span):
    """Separate digits on different baselines even when MuPDF merges them."""
    chars = span["chars"]
    text = "".join(char["c"] for char in chars)
    if not re.fullmatch(r"[0-9]+", text):
        return [{**span, "text": text}]
    groups = []
    for char in chars:
        if not groups or abs(char["origin"][1] - groups[-1][0]["origin"][1]) > 0.15 * span["size"]:
            groups.append([])
        groups[-1].append(char)
    return [
        {
            **span,
            "text": "".join(char["c"] for char in group),
            "origin": group[0]["origin"],
            "bbox": (*group[0]["bbox"][:2], group[-1]["bbox"][2], group[0]["bbox"][3]),
            "baseline_split": index > 0,
        }
        for index, group in enumerate(groups)
    ]


def script_marker(base, span):
    if not base["text"].strip() or base["text"][-1].isspace():
        return ""
    if not re.fullmatch(r"[0-9]+", span["text"]):
        return ""
    gap = span["bbox"][0] - base["bbox"][2]
    size = base["size"]
    shift = span["origin"][1] - base["origin"][1]
    if not (-0.25 * size <= gap <= 0.35 * size):
        return ""
    if span["size"] > 0.85 * size and not span.get("baseline_split"):
        return ""
    if shift < -0.15 * size:
        return "^"
    if shift > 0.12 * size:
        return "_"
    return ""


def positioned_page(page, flags):
    lines = [
        {**line, "spans": [part for span in line["spans"] for part in split_digit_span(span)]}
        for block in page.get_text("rawdict", sort=True, flags=flags)["blocks"]
        for line in block.get("lines", [])
    ]
    horizontal = [
        (index, line["spans"]) for index, line in enumerate(lines)
        if line["dir"] == (1.0, 0.0)
    ]
    # MathType can store the final "1." in an equation as its own PDF line.
    # Preserve the indentation of such fragments when flattening the page.
    numbered = [line["bbox"][0] for line in lines
                if NUMERIC_MARKER.match("".join(s["text"] for s in line["spans"]))]
    number_margin = min(numbered, default=page.rect.x0)
    # Reattach an isolated exponent only if there is one nearby closing delimiter.
    detached = {}
    attachments = {}
    for index, spans in horizontal:
        visible = [span for span in spans if span["text"].strip()]
        if len(visible) != 1 or not re.fullmatch(r"[0-9]+", visible[0]["text"]):
            continue
        exponent = visible[0]
        anchors = [
            base for other_index, other_spans in horizontal
            if other_index != index
            for base in other_spans
            if base["text"].endswith((")", "]", "}"))
            and script_marker(base, exponent) == "^"
            and base["origin"][1] - exponent["origin"][1] <= base["size"]
        ]
        if len(anchors) == 1:
            detached[index] = id(anchors[0])
            attachments.setdefault(id(anchors[0]), []).append(exponent)

    result = []
    for index, line in enumerate(lines):
        if index in detached and len(attachments[detached[index]]) == 1:
            continue
        parts = []
        previous = None
        depth = 0
        for span in line["spans"]:
            marker = (
                script_marker(previous, span)
                if previous and line["dir"] == (1.0, 0.0) else ""
            )
            if marker:
                parts.append(marker + "{")
                depth += 1
            elif depth:
                parts.append("}" * depth)
                depth = 0
            parts.append(span["text"])
            exponents = attachments.get(id(span), [])
            if len(exponents) == 1:
                parts.append("^{" + exponents[0]["text"] + "}")
            previous = span
        parts.append("}" * depth)
        value = "".join(parts)
        if (line["bbox"][0] > number_margin + 12
                and NUMERIC_MARKER.fullmatch(value.strip())):
            value = "    " + value
        result.append(value)
    return "\n".join(result)


def positioned_pages(pdf):
    import fitz

    with fitz.open(pdf) as document:
        return [positioned_page(page, fitz.TEXTFLAGS_TEXT) for page in document]


def extract(pdf, ocr, language, math_layout=False, native_text=False):
    if native_text:
        import pymupdf

        with pymupdf.open(pdf) as document:
            pages = []
            for page in document:
                text = page.get_text("text", sort=True)
                # Sorting can put raised math before an inline scored heading.
                if re.search(rf"\S[ \t]+\d+[.)][ \t]*{SCORE}", text, re.I):
                    text = positioned_page(page, pymupdf.TEXTFLAGS_TEXT)
                pages.append(text)
    elif math_layout:
        pages = positioned_pages(pdf)
    else:
        text = run_command("pdftotext", "-layout", str(pdf), "-").decode("utf-8")
        pages = text.split("\f")
        if pages[-1] == "":
            pages.pop()
    if ocr:
        for index, page in enumerate(pages, 1):
            if not page.strip():
                with tempfile.TemporaryDirectory() as folder:
                    image = Path(folder) / "page"
                    run_command("pdftoppm", "-f", str(index), "-l", str(index),
                                "-r", "300", "-singlefile", "-png", str(pdf), str(image))
                    pages[index - 1] = run_command(
                        "tesseract", str(image.with_suffix(".png")), "stdout",
                        "-l", language
                    ).decode("utf-8")
    return [clean(page) for page in pages]


@cache
def formula_reader():
    """Încarcă modelele o singură dată, la primul enunț de recunoscut."""
    from pix2text.text_formula_ocr import TextFormulaOCR

    return TextFormulaOCR.from_config({"languages": ["ro"]}, enable_formula=True)


def heading_number(label):
    token = label.split()[-1].upper()
    if token.isdecimal():
        return int(token)
    values = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100, "D": 500, "M": 1000}
    digits = [values[char] for char in token]
    return sum(-a if a < b else a for a, b in zip(digits, digits[1:] + [0]))


def page_headings(page, words):
    """Permite punctajul înainte sau după titlu, pe același rând."""
    headings = []
    for word in words:
        if word[4].casefold() not in {"problema", "subiectul"}:
            continue
        middle = (word[1] + word[3]) / 2
        tolerance = (word[3] - word[1]) * 0.4
        row = sorted(
            (w for w in words if abs((w[1] + w[3]) / 2 - middle) <= tolerance),
            key=lambda w: w[0],
        )
        text = " ".join(w[4] for w in row)
        if not MARKER.match(text):
            continue
        match = ORDERED_HEADING.fullmatch(text)
        if not match:
            raise ValueError(f"Pagina {page.number + 1}: verifică rândul titlului {text!r}.")
        # The full heading belongs to the source page. Keep the label as metadata.
        headings.append((min(w[1] for w in row), max(w[3] for w in row),
                         match["label"], text))
    return sorted(headings)


def scored_top(page, y, height):
    """Keep tall fractions and matrices above the number's baseline in the crop."""
    import pymupdf

    # Look up to two text lines above the number for the nearest clear gap.
    clip = (page.rect.x0, max(page.rect.y0, y - 2 * height), page.rect.x1, y)
    if clip[1] >= y:
        return y
    pix = page.get_pixmap(clip=clip, matrix=pymupdf.Matrix(2, 2),
                          colorspace=pymupdf.csGRAY, alpha=False)
    pixels = pix.samples
    gap = 0
    for i in reversed(range(pix.height)):
        if min(pixels[i * pix.stride:(i + 1) * pix.stride], default=255) >= 235:
            gap += 1
            if gap == 3:
                return (pix.y + i + 1) / 2
        else:
            gap = 0
    return max(page.rect.y0, y - 0.15 * height)


def numbered_headings(page, words, *, bottom=None):
    """Mask the inline number and its optional score, preserving the first words."""
    import pymupdf

    if bottom is None:
        bottom = question_bottom(page, words)
    rows = []
    for block in page.get_text("rawdict", flags=pymupdf.TEXTFLAGS_TEXT)["blocks"]:
        for line in block.get("lines", []):
            chars = [ch for span in line["spans"] for ch in span["chars"]]
            line_text = "".join(ch["c"] for ch in chars)
            prefix = NUMERIC_MARKER.match(line_text)
            if not prefix:
                continue
            score = INLINE_SCORE.match(line_text, prefix.end())
            stop = score.end() if score else prefix.end()
            boxes = [ch["bbox"] for ch in chars[:stop] if not ch["c"].isspace()]
            x0, y0 = min(b[0] for b in boxes), min(b[1] for b in boxes)
            x1, y1 = max(b[2] for b in boxes), max(b[3] for b in boxes)
            if (y0 + y1) / 2 >= bottom:
                continue
            height = y1 - y0
            # A PDF can store the middle of an equation in a separate text block.
            if any(w[2] <= x0 and abs((w[1] + w[3] - y0 - y1) / 2) < 0.4 * height
                   for w in words):
                continue
            start = scored_top(page, y0, height) if score else max(page.rect.y0, y0 - 0.15 * height)
            label = f"Problema {prefix[1]}"
            rows.append((start, start, label, line_text[:stop].strip(), (x0, y0, x1, y1)))
    if not rows:
        return []
    # Ignore indented lists within a problem. The question numbers share a margin.
    margin = min(row[4][0] for row in rows)
    return sorted(row for row in rows if row[4][0] - margin <= 12)


def question_bottom(page, words):
    if page.number + 1 != len(page.parent):
        return page.rect.y1
    after = page.rect.y0
    if page.number == 0:
        after = min((w[1] for w in words if NUMERIC_MARKER.match(w[4])), default=after)
    return footer_position(page, words, after)


def footer_position(page, words, after, *, named=False):
    """Separate the final exam instructions from the last problem."""
    tail = sorted((w for w in words if w[1] > after), key=lambda w: (w[1], w[0]))
    starts = {"timp", "timpul", "etapa"} if named else {"notă", "nota", "toate", "1.", "1)"}
    for word in tail:
        if word[4].casefold().rstrip(":") not in starts:
            continue
        top = word[1]
        text = page.get_text("text", clip=(page.rect.x0, top - 1, page.rect.x1, page.rect.y1),
                             sort=True)
        text = text.lstrip()
        if named:
            if NAMED_FOOTER.match(text):
                return top
            continue
        match = EXAM_FOOTER.match(text)
        if match and not has_later_question(text[match.end():], match[0]):
            return top
    return page.rect.y1


def strip_credit(words, top, bottom):
    """Find an isolated credit line below the math before running OCR."""
    inside = [w for w in words if top <= (w[1] + w[3]) / 2 < bottom]
    if not inside:
        return bottom, None
    last = max(inside, key=lambda w: w[1] + w[3])
    line = sorted((w for w in inside if abs(w[1] + w[3] - last[1] - last[3])
                   < last[3] - last[1]), key=lambda w: w[0])
    credit = credit_line(" ".join(w[4] for w in line))
    if credit:
        return min(w[1] for w in line), credit
    return bottom, None


ANGLE_TEX = {"∠": r"\angle", "∡": r"\measuredangle", "∢": r"\sphericalangle"}
GEOMETRY_TEX = {
    "⊥": r"\perp", "∥": r"\parallel", "≡": r"\equiv", "≅": r"\cong",
    "△": r"\triangle", "Δ": r"\Delta", "∩": r"\cap", "∪": r"\cup",
    "ℝ": r"\mathbb{R}", "ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}",
    "%": r"\%", "°": r"^{\circ}", "∘": r"\circ",
    "ℂ": r"\mathbb{C}", "∀": r"\forall", "→": r"\to", "∞": r"\infty",
    "π": r"\pi", "α": r"\alpha", "β": r"\beta", "λ": r"\lambda",
}
# These are Symbol font character codes, not a universal mapping for private glyphs.
SYMBOL_CODES = {
    "\uf022": "∀", "\uf03e": ">", "\uf03c": "<", "\uf05b": "[", "\uf05d": "]",
    "\uf07b": "{", "\uf07d": "}", "\uf070": "π", "\uf061": "α", "\uf062": "β",
    "\uf0a2": "′", "\uf0a3": "≤", "\uf0b3": "≥", "\uf0ce": "∈", "\uf0c7": "∩",
    "\uf02d": "−", "\uf0b9": "≠", "\uf0ae": "→", "\uf0d7": "⋅",
}
PDF_TOKEN = re.compile(
    r"[∠∡∢]\s*[A-Z](?:\s*[A-Z]){2}(?![a-z])|^[a-z](?:\)|\.(?=\s|$))|[Δ△](?=[A-Z])|"
    r"\([A-Z]{2}(?=\s|[,.;]|$)|[^\W\d_]+(?:-[^\W\d_]+)*|\d+(?:[.,]\d+)?|\S"
)
UNREADABLE = re.compile(r"[\ufffd\ue000-\uf8ff\x00-\x08]")
SUSPECT_ANGLE = re.compile(
    r"(?:\\(?:triangleleft|ast|mathtt)\b|[<&*4])[\s{*]*[A-Z]\s*[A-Z]\s*[A-Z](?![a-z])"
)
OCR_DPI = 200
CROP_MARGIN = 18


@dataclass(frozen=True)
class Piece:
    """Un cuvânt sau o formulă. Coordonatele sunt în puncte PDF."""
    left: float
    right: float
    y: float
    size: float
    text: str
    kind: str = "text"
    half_stack: float = 0.0
    base_right: float | None = None

    @property
    def baseline(self):
        return self.y + self.size * 0.32


def visual_rows(pieces, *, glyphs=False):
    # Separate raised digits before tokenization. A later, looser pass groups lines.
    def height(p):
        return p.baseline if glyphs else p.y

    rows = []
    tolerance = 0.14 if glyphs else 0.39
    for item in sorted(pieces, key=height):
        if not rows or height(item) - height(rows[-1][0]) > tolerance * max(item.size, rows[-1][0].size):
            rows.append([])
        rows[-1].append(item)
    return [sorted(row, key=lambda p: p.left) for row in rows]


def classify_token(value, first):
    if value[0] in ANGLE_TEX:
        vertices = "".join(value[1:].split())
        return (ANGLE_TEX[value[0]] + " " + vertices).strip(), "angle"
    if value in GEOMETRY_TEX:
        return GEOMETRY_TEX[value], "math"
    if value in MATH_SYMBOLS:
        return MATH_SYMBOLS[value].strip(), "math"
    if value[0].isdigit():
        return value, "number"
    if value in "=+<>*/-|" or re.fullmatch(r"\(?[A-Z]{1,6}", value):
        return value, "math"
    math_letter = ("\U0001d400" <= first.text <= "\U0001d7ff" or
                   first.kind == "italic" and re.fullmatch(r"[a-zA-Z]|[abcfghijkmnpqrstuvwxyz]{2,3}", value))
    if "-" in value:
        if math_letter or (re.fullmatch(r"[a-zA-Z](?:-[a-zA-Z])+", value)
                           and value.casefold() not in {"s-a", "n-a", "l-a", "m-a", "i-a", "v-a", "s-o", "n-o"}):
            return value.replace("-", " - "), "math"
        return value, "word"
    if re.fullmatch(r"[a-z][.)]", value):
        return value, "word"
    if value.isalpha():
        if value in {"sin", "cos", "tg", "ctg", "log", "ln", "lim"}:
            return rf"\operatorname{{{value}}}", "math"
        if math_letter or len(value) == 1 and value not in {"a", "o"}:
            return value, "math"
        return value, "word"
    return value, "text"


def native_pieces(page, top, bottom, skip_box=None, *, extra_masks=()):
    """Citește caracterele înainte de a grupa fragmente din fonturi diferite."""
    import pymupdf

    chars = []
    masks = [skip_box, *extra_masks] if skip_box else extra_masks
    for block in page.get_text("rawdict", flags=pymupdf.TEXTFLAGS_TEXT)["blocks"]:
        for line in block.get("lines", []):
            for span in line["spans"]:
                size = span["size"]
                symbol = "symbol" in span["font"].lower()
                style = "italic" if span["flags"] & 2 else "text"
                for char in span["chars"]:
                    left, y0, right, y1 = char["bbox"]
                    y = char["origin"][1] - size * 0.32
                    if top <= y < bottom:
                        if masks and any(x0 <= (left + right) / 2 <= x1
                                         and lo <= (y0 + y1) / 2 <= hi
                                         for x0, lo, x1, hi in masks):
                            continue
                        value = char["c"]
                        if symbol:
                            value = SYMBOL_CODES.get(value, value)
                        chars.append(Piece(left, right, y, size, value, style))

    pieces = []
    for row in visual_rows(chars, glyphs=True):
        letters = []
        positions = []
        for index, char in enumerate(row):
            if index and char.left - row[index - 1].right > 0.14 * char.size:
                letters.append(" ")
                positions.append(None)
            # Convert mathematical italic 𝐴 to A without flattening superscripts or ℝ.
            value = char.text
            if "\U0001d400" <= value <= "\U0001d7ff" or "\ufb00" <= value <= "\ufb06":
                value = unicodedata.normalize("NFKC", value)
            if value in {"\u0326", "\u0327", "\u0302", "\u0306"} and letters:
                merged = unicodedata.normalize("NFC", letters[-1] + value)
                if len(merged) == 1:
                    letters[-1] = merged
                    continue
            letters.append(value)
            positions.extend([char] * len(value))
        raw = "".join(letters)
        line = raw.lstrip()
        positions = positions[len(raw) - len(line):]
        for match in PDF_TOKEN.finditer(line):
            first = positions[match.start()]
            last = positions[match.end() - 1]
            value, kind = classify_token(match[0], first)
            if value == "a" and kind == "word":
                before, after = line[:match.start()].rstrip(), line[match.end():].lstrip()
                if before.endswith(("(", "[", "{", "+", "−", "-", "=", "|")) or after.startswith(("=", "∈", "+", "−", "-")):
                    kind = "math"
            pieces.append(Piece(first.left, last.right, first.y, first.size, value, kind))
    return sorted(pieces, key=lambda p: p.y)


def join_units(pieces):
    """Un cerc de compunere devine grad numai dacă este ridicat lângă un număr."""
    used = set()
    measures = []
    for unit in pieces:
        if unit.text not in {r"\%", r"^{\circ}", r"\circ"}:
            continue
        candidates = [p for p in pieces if p.kind == "number" and p not in used
                      and -0.15 * p.size <= unit.left - p.right <= 0.45 * p.size
                      and -0.22 * p.size <= p.y - unit.y <= 0.85 * p.size]
        if len(candidates) != 1:
            continue
        number = candidates[0]
        if unit.text == r"\circ" and number.y - unit.y < 0.15 * number.size:
            continue
        suffix = r"\%" if unit.text == r"\%" else r"^{\circ}"
        measures.append(Piece(number.left, unit.right, number.y,
                              number.size, number.text + suffix, "measure"))
        used.update((number, unit))
    return [p for p in pieces if p not in used] + measures


def join_fractions(pieces, image, origin, scale, warnings):
    """Reface fracții simple doar dacă se vede o bară între cele două rânduri."""
    gray = image.convert("L")
    consumed = set()
    fractions = []
    for i, upper in enumerate(pieces):
        if upper.kind not in {"angle", "number"} or i in consumed:
            continue
        for j in range(i + 1, len(pieces)):
            lower = pieces[j]
            dy = lower.y - upper.y
            if dy > 2.4 * upper.size:
                break
            variable = (upper.kind == "number" and lower.kind in {"math", "script"}
                        and re.fullmatch(r"[a-zA-Z](?:\^\{[a-zA-Z0-9]+\})?", lower.text))
            if j in consumed or (upper.kind != lower.kind and not variable) or dy < 0.63 * upper.size:
                continue
            if abs(upper.left + upper.right - lower.left - lower.right) > 0.55 * upper.size:
                continue
            left = min(upper.left, lower.left)
            right = max(upper.right, lower.right)
            x0 = round((left + 0.04 * upper.size) * scale - origin[0])
            x1 = round((right - 0.04 * upper.size) * scale - origin[0])
            middle = (upper.y + lower.y) / 2
            y0 = round((middle - dy * 0.18) * scale - origin[1])
            y1 = round((middle + dy * 0.18) * scale - origin[1])
            if x1 <= x0 or y1 <= y0:
                continue
            if not any(gray.crop((x0, y, x1, y + 1)).getextrema()[1] < 200 for y in range(y0, y1)):
                if upper.kind == "angle" and dy < 1.65 * upper.size:
                    warnings.add("Unghiuri suprapuse. Verifică dacă lipsește o bară de fracție.")
                continue
            tex = rf"\frac{{{upper.text}}}{{{lower.text}}}"
            kind = "angle" if upper.kind == "angle" else "fraction"
            fractions.append(Piece(left, right, middle, upper.size, tex, kind, dy / 2))
            consumed.update((i, j))
            break
    return [item for i, item in enumerate(pieces) if i not in consumed] + fractions


def join_scripts(pieces, warnings):
    """Attach scripts by baseline and horizontal gap, preserving nested powers."""
    children = {}
    attached = set()
    for i in sorted(range(len(pieces)), key=lambda n: pieces[n].left):
        mark = pieces[i]
        prime = mark.text in {"′", "'", "’", "\uf0a2"}
        star = mark.text in {"∗", "*"}
        if not prime and not star and not re.fullmatch(r"\d+|[a-zA-Z]", mark.text):
            continue
        candidates = []
        for j, base in enumerate(pieces):
            if base.left >= mark.left or j in children:
                continue
            gap = (mark.left - base.right) / base.size
            if not -0.18 <= gap <= 0.32:
                continue
            shift = (base.baseline - mark.baseline) / base.size
            if prime:
                if not re.fullmatch(r"[A-Z]+|[a-z]", base.text) or not -0.12 <= shift <= 0.88:
                    continue
                if mark.text == "\uf0a2" and not base.text.isupper():
                    continue
                marker = "'"
            elif star:
                # Only a raised, smaller star on a number set is a superscript.
                if not (re.fullmatch(r"\\mathbb\{[NQZRC]\}", base.text)
                        and 0.18 <= shift <= 0.88 and 0.42 <= mark.size / base.size <= 0.89):
                    continue
                marker = "^"
            else:
                if not (re.fullmatch(r"[A-Za-z]{1,6}|\d+(?:[.,]\d+)?|[)\]}]", base.text)
                        and (base.kind != "word" or base.text == "a")):
                    continue
                # The smallest two levels of a power tower can share a font size.
                nested = j in attached and 0.24 <= shift <= 0.7 and gap >= -0.06
                if not 0.42 <= mark.size / base.size <= (1.03 if nested else 0.89):
                    continue
                if not (0.18 <= shift <= (1.18 if base.text in ")]}" else 0.88)
                        or -0.52 <= shift <= -0.13):
                    continue
                marker = "^" if shift > 0 else "_"
            candidates.append((abs(gap), j, marker))
        if not candidates:
            continue
        candidates.sort()
        if len(candidates) > 1 and candidates[1][0] < candidates[0][0] + 0.06:
            warnings.add("Verifică baza unui exponent, indice sau prim ambiguu.")
            continue
        _, j, marker = candidates[0]
        children[j] = (i, marker)
        attached.add(i)

    def build(i):
        base = pieces[i]
        if i not in children:
            return base
        child, marker = children[i]
        mark = build(child)
        value = "*" if mark.text == "∗" else mark.text
        suffix = "'" if marker == "'" else marker + "{" + value + "}"
        prefix = r"\}" if base.text == "}" else base.text
        return replace(base, right=mark.right, text=prefix + suffix,
                       kind="primed" if marker == "'" else "script", base_right=base.right,
                       half_stack=abs(base.y - mark.y) + mark.half_stack)

    result = [build(i) for i in range(len(pieces)) if i not in attached]
    if any(p.text in {"′", "\uf0a2"} for p in result):
        warnings.add("Verifică semnul prim și litera asociată.")
    return result


MATH_KINDS = {"angle", "fraction", "measure", "math", "number", "script", "primed", "latex"}


def fold_radicals(row, pieces, bars):
    """Reface radicalii din interior spre exterior, numai dacă fiecare bară e clară."""
    roots = [p for p in row if p.text == "√"]
    indices = set()
    rules = []
    for root in roots:
        size = root.size
        candidates = [b for b in bars if abs(b.x0 - root.right) <= 0.15 * size
                      and 0.3 * size <= root.y - b.y1 <= 1.65 * size]
        if len(candidates) != 1:
            return None
        bar = candidates[0]
        # A small index often appears on a separate line in the PDF text layer.
        marks = [p for p in pieces if root.left - 0.28 * size <= (p.left + p.right) / 2
                 <= root.right - 0.1 * size and bar.y0 - 0.2 * size <= p.y < root.y - 0.2 * size]
        degree = ""
        if marks:
            mark = marks[0]
            if (len(marks) != 1 or mark in indices or mark.size > 0.85 * size
                    or not re.fullmatch(r"[a-zA-Z]|\d+", mark.text)):
                return None
            indices.add(mark)
            degree = f"[{mark.text}]"
        rules.append((root, bar, degree))

    terms = [p for p in row if p not in indices]
    for root, bar, degree in sorted(rules, key=lambda rule: rule[1].width):
        if root not in terms:
            return None
        i = terms.index(root)
        body = [p for p in terms[i+1:] if (p.left + p.right) / 2 < bar.x1]
        if (not body or abs(body[0].left - bar.x0) > 0.25 * root.size
                or abs(body[-1].right - bar.x1) > 0.2 * root.size or len(body) % 2 == 0):
            return None
        # Accept a simple sequence of operands and signs. An unparsed inner
        # root, a missing operand or a cut-off token invalidates the entire row.
        if any(p.kind not in {"number", "radical", "fraction", "script"}
               and not re.fullmatch(r"[a-zA-Z]", p.text) for p in body[::2]):
            return None
        if any(p.text not in {"+", "-", r"\cdot", r"\times"} for p in body[1::2]):
            return None
        tex = "\\sqrt" + degree + "{" + " ".join(p.text for p in body) + "}"
        terms[i:i+1+len(body)] = [replace(root, right=bar.x1, text=tex, kind="radical",
                                         half_stack=root.y - bar.y0)]
    return terms, indices


def native_displays(page, pieces):
    """Conservă formulele centrate citite integral din text și barele PDF."""
    if not any(p.text == "√" or p.kind == "fraction" for p in pieces):
        return pieces
    bars = []
    if any(p.text == "√" for p in pieces):
        bars = [d["rect"] for d in page.get_drawings() if len(d["items"]) == 1
                and d["items"][0][0] in {"re", "l"}
                and d["rect"].height <= 1.5 and d["rect"].width >= 2]
    used = set()
    displays = []
    for row in visual_rows(pieces):
        if not any(p.text == "√" or p.kind == "fraction" for p in row):
            continue
        if not any(p.text in {"=", r"\in", r"\notin", r"\ge", r"\le", "<", ">"} for p in row):
            continue
        center = (row[0].left + row[-1].right) / 2
        if abs(center - (page.rect.x0 + page.rect.x1) / 2) > 0.1 * page.rect.width:
            continue
        if any(p.kind not in {"math", "number", "script", "fraction"}
               and p.text not in {"√", ",", ".", ";"} for p in row):
            continue
        folded = fold_radicals(row, pieces, bars)
        if folded is None:
            continue
        terms, indices = folded
        y = median(p.y for p in row)
        size = median(p.size for p in row)
        left, right = min(p.left for p in [*row, *indices]), row[-1].right
        height = max(abs(p.y - y) + p.half_stack for p in terms)
        covered = set(row) | indices
        # Do not silently flatten other stacked text within a candidate display.
        if any(p not in covered and left < p.right and p.left < right
               and abs(p.y - y) <= max(height, size * 0.85) for p in pieces):
            continue
        tex = re.sub(r" +([,.;])", r"\1", " ".join(p.text for p in terms))
        displays.append(Piece(left, right, y, size, tex, "display", height))
        used.update(covered)
    return [p for p in pieces if p not in used] + displays


def math_delimiters(row):
    """Keep paired brackets inside math only when the contents are mathematical."""
    stack = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for i, p in enumerate(row):
        if p.text in pairs.values():
            stack.append(i)
        elif p.kind in {"word", "ocr", "display"}:
            stack.clear()
        elif stack:
            close = p.text.removeprefix("\\")[:1]
            if close not in pairs or (p.kind == "latex" and len(p.text) > 1):
                continue
            start = stack.pop()
            if row[start].text != pairs[close] or not any(q.kind in MATH_KINDS for q in row[start+1:i]):
                continue
            for j in (start, i):
                value = row[j].text
                if value in ("{", "}"):
                    value = "\\" + value
                row[j] = replace(row[j], text=value, kind="math")
    return row


def assemble_text(pieces):
    """Păstrează ordinea vizuală și delimitatorii LaTeX ai formulelor."""
    lines = []
    for row in visual_rows(pieces):
        line = ""
        math = []
        for item in math_delimiters(row):
            if item.kind in MATH_KINDS:
                if item.kind == "primed" and math and re.fullmatch(r"(?:[A-Z]+')+", math[-1]):
                    math[-1] += item.text
                    continue
                math.append(item.text)
                continue
            if math:
                line += " $" + " ".join(math) + "$"
                math.clear()
            if item.kind == "display":
                line += "\n\n$$\n" + item.text + "\n$$\n\n"
            elif item.text in ".,;:!?)]" and line:
                line += item.text
            elif line.endswith(("(", "[")):
                line += item.text
            else:
                line += " " + item.text
        if math:
            line += " $" + " ".join(math) + "$"
        line = line.strip()
        if lines and (re.match(r"^[a-z][.)]", line) or line.startswith("$$") or lines[-1].endswith("$$")):
            lines.append("")
        lines.append(line)
    return clean("\n".join(lines))


def simple_geometry(matched):
    """Nu lăsa OCR-ul să modifice o semidreaptă sau o relație geometrică lizibilă."""
    if any(p.kind == "primed" for p in matched):
        return all(p.kind == "primed" or p.text in {",", ".", ";", ":", "(", ")", r"\parallel", r"\perp"}
                   or re.fullmatch(r"[A-Z]+", p.text) for p in matched)
    if not any(p.text in {r"\perp", r"\parallel"} or re.fullmatch(r"\([A-Z]{2}", p.text)
               for p in matched):
        return False
    return all(p.text in {r"\perp", r"\parallel", ",", ".", ";", ":"}
               or re.fullmatch(r"\(?[A-Z]{2}", p.text) for p in matched)


def protected_words(matched):
    """Keep actual prose, but allow variables in older, non-italic equation fonts."""
    expression = any(p.kind in {"script", "number", "fraction"} or p.text in {
        "=", "+", "-", ">", "<", r"\ge", r"\le", r"\in", r"\to", r"\cdot", r"\mid"
    } or UNREADABLE.search(p.text) for p in matched)
    return [p for p in matched if p.kind == "word"
            and not (expression and re.fullmatch(r"a|[abcxyz]{2,3}|log[abc]", p.text))]


def keep_scripts(tex, matched, warnings):
    """Resolve an omitted final power only at the same closing delimiter."""
    scripts = [p for p in matched if p.kind == "script"]
    if not scripts:
        return tex
    final = max(matched, key=lambda p: p.right)
    if final.kind == "script":
        tail = re.fullmatch(r"(\\\}|[)\]])([\^_]\{.+\})", final.text)
        if tail and tex.endswith(tail[1]):
            tex += tail[2]
    compact = re.sub(r"\s+", "", tex)
    for token in ("^", "_"):
        if compact.count(token) < sum(p.text.count(token) for p in scripts):
            warnings.add("OCR a omis exponenți sau indici. Verifică formula în PDF.")
            if not any(UNREADABLE.search(p.text) or p.text in {"√", "∑", "∫"} for p in matched):
                return None
    return tex


def native_literals(matched):
    """Keep the original endpoints of intervals and digits of long numeric lists."""
    if not matched or max(p.y for p in matched) - min(p.y for p in matched) > 0.3 * matched[0].size:
        return None
    raw = "".join(p.text for p in sorted(matched, key=lambda p: p.left))
    if re.fullmatch(r"(?:[A-Za-z]=)?[(\[]-?\d+,-?\d+[)\]]", raw):
        return raw
    raw = raw.replace(r"\cdots", "...").replace("…", "...")
    if raw.count(",") >= 4 and re.fullmatch(r"\d+(?:,(?:\d+|\.{3})){4,}", raw):
        return raw.replace("...", r"\ldots")
    return None


def retry_formula(crop, bounds, words, matched, origin, scale):
    """Re-read a single formula when a detector box also caught adjacent prose."""
    from PIL import ImageOps

    left, top, right, bottom = bounds
    content = [p for p in matched if p not in words and p.text not in ".,;:!?"]
    if len(content) < 2 or not any(p.kind in MATH_KINDS for p in content):
        return None
    start = min(p.left for p in content)
    end = max(p.right for p in content)
    for word in words:
        if word.right <= start:
            left = max(left, (start + word.right) / 2)
        elif word.left >= end:
            right = min(right, (end + word.left) / 2)
        else:
            # Never crop through a word or combine separate mathematical clauses.
            return None
    if right <= left or bottom <= top:
        return None
    region = (max(0, round(left * scale - origin[0])), max(0, round(top * scale - origin[1])),
              min(crop.width, round(right * scale - origin[0])), min(crop.height, round(bottom * scale - origin[1])))
    if region[2] - region[0] < 12 or region[3] - region[1] < 8:
        return None
    patch = ImageOps.expand(crop.crop(region), border=8, fill="white")
    try:
        tex = formula_reader().recognize_formula(patch, return_text=True)
    except (AttributeError, RuntimeError, TypeError, ValueError, OSError):
        return None
    if not isinstance(tex, str) or not tex.strip() or UNREADABLE.search(tex) or "$" in tex:
        return None
    return left, right, tex.strip()


def merge_recognition(pieces, boxes, origin, scale, warnings, crop=None):
    """Înlocuiește doar zonele de formulă. Cuvintele și subpunctele rămân din PDF."""
    size = median(p.size for p in pieces) if pieces else 12
    replaced = set()
    inserts = []
    for box in boxes:
        text = box["text"].strip()
        if not text:
            continue
        xs, ys = zip(*box["position"])
        left, right = [(x + origin[0]) / scale for x in (min(xs), max(xs))]
        top, bottom = [(y + origin[1]) / scale for y in (min(ys), max(ys))]
        hits = [i for i, p in enumerate(pieces)
                if left <= (p.left + (p.base_right or p.right)) / 2 <= right
                and top - 0.1 * p.size <= p.y <= bottom + 0.1 * p.size]
        matched = [pieces[i] for i in hits]
        nearby = [p for p in pieces if p.left < right and p.right > left
                  and top - 0.15 * p.size - p.half_stack <= p.y <= bottom + 0.15 * p.size + p.half_stack]
        # A detector can split a display into several boxes, even at its index.
        if any(p.kind == "display" for p in nearby):
            if any(p.kind != "display" for p in matched) and box["type"] != "text":
                warnings.add("Verifică zona OCR care depășește formula reconstruită din PDF.")
            continue
        y = (top + bottom) / 2
        if box["type"] == "text":
            if any(not UNREADABLE.search(p.text) for p in nearby):
                continue
            kind = "ocr"
        else:
            if any(p.kind in {"angle", "measure"} for p in nearby) or simple_geometry(matched):
                if any(UNREADABLE.search(p.text) or p.text in "√∫∑" for p in matched):
                    warnings.add("Verifică formula care include un unghi sau o măsură.")
                continue
            prose = protected_words(matched)
            if prose:
                if not any(p.kind in MATH_KINDS or UNREADABLE.search(p.text) for p in matched):
                    continue
                retry = retry_formula(crop, (left, top, right, bottom), prose, matched, origin, scale) if crop is not None else None
                if not retry:
                    warnings.add("Verifică formula care se suprapune peste cuvinte.")
                    continue
                left, right, text = retry
                hits = [i for i in hits if pieces[i] not in prose]
                matched = [pieces[i] for i in hits]
                warnings.add("Verifică formula recitită separat de textul vecin.")
            if not hits and nearby:
                continue
            if len(matched) == 1 and matched[0].kind == "number" and re.fullmatch(r"[\d\s{}_]+", text):
                continue
            if (any(p.kind == "fraction" for p in nearby)
                    and all(p.kind == "fraction" or p.text in {"=", ",", ".", ";"} for p in matched)):
                continue
            # Keep original sentence punctuation on the right edge of a formula.
            if matched:
                edge = max(hits, key=lambda i: pieces[i].right)
                mark = pieces[edge].text
                if mark in {".", ",", ";", ":", "!", "?"}:
                    hits.remove(edge)
                    if text.endswith(mark):
                        text = text[:-1].rstrip()
                    if not text or not hits:
                        continue
            matched = [pieces[i] for i in hits]
            if (box["type"] == "embedding" and all(p.kind in MATH_KINDS for p in matched)
                    and any(p.kind == "fraction" or p.text.endswith("^{*}") for p in matched)):
                # Keep the native spacing when both methods agree on every token.
                native = "".join(p.text for p in sorted(matched, key=lambda p: p.left))
                if "".join(native.split()) == "".join(text.split()):
                    continue
            text = native_literals(matched) or keep_scripts(text, matched, warnings)
            if not text:
                continue
            if any(p.kind == "primed" for p in matched):
                if text.count("'") + text.count(r"\prime") < sum(p.kind == "primed" for p in matched):
                    warnings.add("OCR a omis semne prim. Verifică literele în PDF.")
                    continue
            # A detector may start at '=', leaving the same sign just outside its box.
            if text.startswith("=") and any(p.text == "=" and i not in hits
                                             and -0.5 * size <= left - p.right <= 0.3 * size
                                             and top <= p.y <= bottom for i, p in enumerate(pieces)):
                text = text[1:].lstrip()
                if not text:
                    continue
            text = re.sub(r"\\root\s*(?:\{\s*(\d+|[A-Za-z])\s*\}|(\d+|[A-Za-z]))\s*\\of\s*(?=\{)",
                          lambda m: rf"\sqrt[{m[1] or m[2]}]", text)
            kind = "display" if box["type"] == "isolated" else "latex"
            if kind == "latex":
                # Inline powers and fractions may shift the middle of the OCR rectangle.
                anchors = [p for p in pieces if p.kind == "word" and abs(p.y - y) < 0.55 * size]
                if anchors:
                    y = min(anchors, key=lambda p: abs(p.y - y)).y
        if SUSPECT_ANGLE.search(text):
            warnings.add("Verifică simbolul din fața literelor și notația unghiurilor.")
        if replaced.intersection(hits):
            warnings.add("Verifică zonele OCR suprapuse.")
            continue
        replaced.update(hits)
        inserts.append(Piece(left, right, y, size, text, kind))
    return [p for i, p in enumerate(pieces) if i not in replaced] + inserts


def subpart_score_boxes(words, top, bottom):
    """Mask a score only when it immediately precedes a subpart such as a)."""
    for word in words:
        left, y0, right, y1, value = word[:5]
        middle = (y0 + y1) / 2
        if not (top <= middle < bottom and re.fullmatch(SCORE, value, re.I)):
            continue
        height = y1 - y0
        row = [w for w in words if abs((w[1] + w[3]) / 2 - middle) < 0.4 * height]
        if any(w[0] < left for w in row):
            continue
        following = min((w for w in row if w[0] >= right), default=None)
        if following and following[0] - right < 2 * height and re.fullmatch(r"[a-z][.)]", following[4]):
            yield word[:4]


def recognize_strip(page, top, bottom, words, segment, skip_box=None):
    from PIL import Image, ImageOps

    pix = page.get_pixmap(dpi=OCR_DPI, clip=(page.rect.x0, top, page.rect.x1, bottom),
                          colorspace="rgb", alpha=False)
    if not pix.width or not pix.height:
        return ""
    image = Image.frombytes("RGB", (pix.width, pix.height), pix.samples)
    scale = OCR_DPI / 72
    extra_masks = list(subpart_score_boxes(words, top, bottom))
    for x0, y0, x1, y1 in ([skip_box] if skip_box else []) + extra_masks:
        image.paste("white", (int(x0 * scale) - pix.x, int(y0 * scale) - pix.y,
                              int(x1 * scale) + 1 - pix.x, int(y1 * scale) + 1 - pix.y))
    ink = image.convert("L").point(lambda value: 255 if value < 215 else 0).getbbox()
    if ink is None:
        return ""
    crop = ImageOps.expand(image.crop(ink), border=CROP_MARGIN, fill="white")
    location = f"Pagina {page.number + 1}, {segment['label']}"
    warnings = set()
    origin = (pix.x + ink[0] - CROP_MARGIN, pix.y + ink[1] - CROP_MARGIN)
    pieces = join_units(native_pieces(page, top, bottom, skip_box, extra_masks=extra_masks))
    pieces = join_scripts(pieces, warnings)
    pieces = join_fractions(sorted(pieces, key=lambda p: p.y), image, (pix.x, pix.y), scale, warnings)
    pieces = native_displays(page, pieces)
    try:
        boxes = formula_reader().recognize(crop, return_text=False, resized_shape=min(crop.width, 1600))
        if not pieces:
            warnings.add("Fără text selectabil în această zonă. Verifică transcrierea OCR.")
        combined = merge_recognition(pieces, boxes, origin, scale, warnings, crop)
        roots = sum(p.text.count("√") + p.text.count(r"\sqrt") for p in pieces)
        if roots and sum(p.text.count(r"\sqrt") for p in combined) != roots:
            warnings.add("Verifică numărul de radicali și indicii lor în PDF.")
        if any(p.text in ANGLE_TEX.values() for p in combined):
            warnings.add("Verifică literele care urmează semnului de unghi.")
        if any(p.kind == "text" and UNRESOLVED_MATH.search(p.text) for p in combined):
            warnings.add("Verifică formulele rămase în textul PDF.")
        text = assemble_text(combined)
        if re.search(r"(?m)^\$[ \t]*\d[\d \t]*\$$|=\s*=|\{\}\s*_\s*\{\d+\}", text):
            warnings.add("Verifică numerele izolate, indicii și semnele de egalitate repetate.")
    except Exception as error:
        raise RuntimeError(f"{location}: Pix2Text: {error}") from error
    if not isinstance(text, str) or not text.strip():
        raise ValueError(f"{location}: Pix2Text nu a recunoscut conținutul vizibil.")
    parts = [w[4] for w in words if top <= (w[1] + w[3]) / 2 < bottom
             and re.fullmatch(r"[a-z][.)]", w[4])]
    missing = [part for part in dict.fromkeys(parts)
               if not re.search(r"(?<!\w)" + re.escape(part), text)]
    if missing:
        warnings.add(f"Verifică etichetele de subpunct {' '.join(missing)}.")
    if UNREADABLE.search(text):
        warnings.add("Caractere neidentificate în stratul de text al PDF-ului.")
    for message in sorted(warnings):
        warning = f"{location}: {message}"
        segment.setdefault("ocr_warnings", []).append(warning)
        print(warning, file=sys.stderr)
    return clean(text)


def extract_ordered(pdf, expected=None):
    """Taie la titlurile PDF native; paginile și enunțurile provin din aceleași decupaje."""
    import pymupdf

    layouts = []
    numbers = []
    pages = []
    segments = []
    current = None
    with pymupdf.open(pdf) as document:
        for page in document:
            words = page.get_text("words")
            if not words:
                raise ValueError(f"Pagina {page.number + 1}: lipsește stratul de text. Pentru --ordered-math, "
                                 "aplică întâi OCR pentru a obține un PDF cu text selectabil.")
            if page.rotation != 0:
                raise ValueError(f"Pagina {page.number + 1}: verifică rotația paginii.")
            rows = page_headings(page, words)
            numbers.extend(heading_number(row[2]) for row in rows)
            layouts.append((words, [(*row, None) for row in rows]))
        numeric = not numbers
        if numeric:
            # A numbered footer must be excluded before margin and sequence checks.
            bottoms = [question_bottom(page, words) for page, (words, _) in zip(document, layouts)]
            layouts = [(words, numbered_headings(page, words, bottom=bottom))
                       for page, (words, _), bottom in zip(document, layouts, bottoms)]
            numbers = [heading_number(row[2]) for _, rows in layouts for row in rows]
        if not numbers:
            raise ValueError("PDF-ul are text, dar nu am găsit titluri de forma «Problema 1» sau «1. Enunț».")
        if numbers != list(range(1, len(numbers) + 1)):
            raise ValueError(f"Numerotarea titlurilor trebuie verificată: {numbers}.")
        if expected is not None and len(numbers) != expected:
            raise ValueError(f"Se așteptau {expected} probleme; s-au găsit {len(numbers)}.")

        for page, (words, rows) in zip(document, layouts):
            page_number = page.number + 1
            blocks = []
            top = page.rect.y0
            mask = None
            scored = False
            bottom = bottoms[page.number] if numeric else page.rect.y1
            if not numeric and page_number == len(layouts):
                after = rows[-1][1] if rows else page.rect.y0
                bottom = footer_position(page, words, after, named=True)
            # The last boundary also handles a page containing only a continuation.
            for start, end, label, full_heading, next_mask in [
                *rows, (bottom, bottom, None, None, None)
            ]:
                if top < start:
                    if current is None:
                        header = page.get_text("text", clip=(page.rect.x0, top, page.rect.x1, start), sort=True)
                        blocks.append(clean(header))
                    else:
                        stop, credit = start, None
                        if not numeric or (mask and scored):
                            stop, credit = strip_credit(words, top, start)
                        body = recognize_strip(page, top, stop, words, current, mask)
                        if body:
                            blocks.append(body)
                            current["fragments"].append(body)
                            current["last_page"] = page_number
                        if credit:
                            # Keep printed credits only in the full document text.
                            blocks.append(credit)
                if label is not None:
                    blocks.append(full_heading)
                    scored = INLINE_SCORE.search(full_heading)
                    current = {"ordinal": len(segments) + 1, "label": label,
                               "first_page": page_number, "last_page": page_number,
                               "fragments": []}
                    segments.append(current)
                top = end
                mask = next_mask
            if bottom < page.rect.y1:
                blocks.append(clean(page.get_text("text", clip=(page.rect.x0, bottom - 1,
                                                               page.rect.x1, page.rect.y1), sort=True)))
            pages.append("\n\n".join(block for block in blocks if block))
    for segment in segments:
        fragments = segment.pop("fragments")
        if not fragments:
            raise ValueError(f"{segment['label']}: enunț gol.")
        segment["statement"] = "\n\n".join(fragments).strip()
    return pages, segments


MATH_SYMBOLS = {
    "−": "-", "∶": r"\div ", "∙": r"\cdot ", "⋅": r"\cdot ", "×": r"\times ",
    "⋯": r"\cdots ", "≤": r"\le ", "≥": r"\ge ", "≠": r"\ne ",
    "∈": r"\in ", "∉": r"\notin ", "∣": r"\mid ",
}
DISPLAY_MATH = re.compile(r"^[𝑎-𝑧𝐴-𝑍A-Za-z](?:_\{[0-9]+\})?\s*(?:=|≤|≥|∈|∉)")
MATH_CONTINUATION = re.compile(r"^(?:[+−)\]]|[-*/]\s)")
INLINE_POWER = re.compile(r"\([𝑎-𝑧𝐴-𝑍a-zA-Z0-9+−\- ]+\)\^\{[0-9]+\}")
UNRESOLVED_MATH = re.compile(r"[\u0305\u033f√∑∫]|\n\s*\d+\s*\n")


def latex_math(text):
    parts = []
    braces = []
    for index, char in enumerate(text):
        if char == "{":
            argument = index > 0 and text[index - 1] in "^_"
            braces.append(argument)
            parts.append("{" if argument else r"\{")
        elif char == "}":
            argument = braces.pop() if braces else False
            parts.append("}" if argument else r"\}")
        elif char in MATH_SYMBOLS:
            parts.append(MATH_SYMBOLS[char])
        else:
            parts.append(unicodedata.normalize("NFKC", char))
    return "".join(parts).strip()


def latex_statement(text):
    """Format recognizable math; retain uncertain notation for source review."""
    lines = text.splitlines()
    result = []
    index = 0
    while index < len(lines):
        line = lines[index].strip()
        index += 1
        if DISPLAY_MATH.match(line) and not UNRESOLVED_MATH.search(line):
            formula = [line]
            while index < len(lines) and MATH_CONTINUATION.match(lines[index].strip()):
                continuation = lines[index].strip()
                if UNRESOLVED_MATH.search(continuation) or re.search(r"[a-zA-Z]{2,}", continuation):
                    break
                formula.append(continuation)
                index += 1
            result.append(r"\[" + latex_math(" ".join(formula)) + r"\]")
        else:
            result.append(INLINE_POWER.sub(
                lambda match: r"\(" + latex_math(match[0]) + r"\)", lines[index - 1]
            ))
    return "\n".join(result)


def without_heading(statement, label):
    """Elimină un singur titlu inițial, doar dacă se potrivește cu eticheta."""
    text = statement.lstrip()
    match = MARKER.match(text)
    if not match or not isinstance(label, str):
        return statement
    expected = " ".join(label.split()).rstrip(".:)").strip().casefold()
    if " ".join(match["label"].split()).casefold() != expected:
        return statement
    # Do not consume a minus sign or a subpart at the start of the next line.
    prefix = rf"^[ \t]*(?:[.:)–—]|-(?=\s|$))?(?:\s*{SCORE})?"
    return re.sub(prefix, "", text[match.end():], count=1, flags=re.I).lstrip()


def candidates(pages, math_layout=False):
    joined = question_text(pages)
    matches = list(MARKER.finditer(joined))
    numeric = not matches
    if numeric:
        matches = list(NUMERIC_MARKER.finditer(joined))
        if not matches:
            return
        # Use the outer margin, excluding indented numbered sublists.
        margin = min(m.start(1) - m.start() for m in matches)
        matches = [m for m in matches if m.start(1) - m.start() <= margin + 2]
        numbers = [int(m[1]) for m in matches]
        if numbers != list(range(1, len(numbers) + 1)):
            raise ValueError(f"Numerotarea titlurilor trebuie verificată: {numbers}.")
    raised = ""
    for number, match in enumerate(matches, 1):
        end = matches[number].start() if number < len(matches) else len(joined)
        block = joined[match.end() if numeric else match.start():end].rstrip()
        if numeric and (score := INLINE_SCORE.match(block)):
            block = block[score.end():].lstrip(" \t")
            block, raised = raised + block, ""
            # A numerator from the next question can sort above its heading.
            # Only move fragments on the same page past a confirmed source line.
            next_scored = number < len(matches) and INLINE_SCORE.match(joined, matches[number].end())
            lines = block.split("\n")
            for idx in range(len(lines) - 1, 0, -1):
                if credit_line(lines[idx]):
                    raised = "\n".join(lines[idx + 1:]).strip()
                    if raised:
                        raised += "\n"
                    block = "\n".join(lines[:idx]).rstrip()
                    break
                if not next_scored or "\f" in lines[idx] or re.search(r"[^\W\d_]{3,}", lines[idx]):
                    break
        heading, separator, body = block.partition("\n")
        heading = re.sub(rf"[ \t]*{SCORE}[ \t]*$",
                         "", heading, flags=re.IGNORECASE)
        body = re.sub(
            rf"(?im)^[ \t]*{SCORE}[ \t]*(?:\n|$)",
            "", body,
        )
        if not numeric:
            body = SUBPART_SCORE.sub("", body)
            before, newline, last = body.rpartition("\n")
            if newline and credit_line(last):
                body = before.rstrip()
        label = f"Problema {number}" if numeric else match["label"]
        block_text = (heading + separator + body).replace("\f", "\n\n").strip()
        statement = block_text if numeric else without_heading(block_text, label)
        if not statement:
            raise ValueError(f"{label}: enunț gol.")
        yield {
            "ordinal": number,
            "label": label,
            "first_page": joined.count("\f", 0, match.start()) + 1,
            "last_page": joined.count("\f", 0, match.start()) + block.count("\f") + 1,
            "statement": latex_statement(statement) if math_layout else statement,
        }


def emit(stream, row):
    stream.write(json.dumps(row, ensure_ascii=False) + "\n")


def _rewrite_statements(source, suffix, edit=None, *, single=False):
    """Scrie o copie nouă. Fără o funcție de editare, actualizează doar hash-urile."""
    source = Path(source)
    if source.is_dir():
        source = source / "problems.jsonl"
    target = source.with_name(source.stem + suffix + ".jsonl")
    changed = total = 0
    with source.open(encoding="utf-8-sig", newline="") as stream:
        output = target.open("x", encoding="utf-8", newline="")
        try:
            with output:
                for total, line in enumerate(stream, 1):
                    try:
                        row = json.loads(line)
                    except json.JSONDecodeError as error:
                        raise ValueError(f"Rândul {total}: {error.msg}") from error
                    if not isinstance(row, dict) or not isinstance(row.get("statement"), str):
                        raise ValueError(f"Rândul {total}: lipsește câmpul statement.")
                    if edit is not None and not edit(row):
                        output.write(line)
                        continue
                    if not row["statement"].strip():
                        raise ValueError(f"Rândul {total}: enunț gol după modificare.")
                    if edit is None or "text_sha256" in row:
                        new_hash = statement_hash(row["statement"])
                        if edit is None and row.get("text_sha256") == new_hash:
                            output.write(line)
                            continue
                        row["text_sha256"] = new_hash
                    changed += 1
                    emit(output, row)
                if single and changed != 1:
                    raise ValueError(f"Trebuie să existe un singur rând cu acest problem_id. Am găsit {changed}.")
        except BaseException:
            target.unlink(missing_ok=True)
            raise
    print(f"{changed} din {total} enunțuri actualizate în {target}")
    return target


def rehash_statements(source):
    """Recalculează text_sha256 după corecturi manuale, fără a modifica enunțurile."""
    return _rewrite_statements(source, "_rehashed")


def strip_labels(source):
    def remove_label(row):
        body = without_heading(row["statement"], row.get("label"))
        if not body.strip() or body != row["statement"]:
            row["statement"] = body
            return True
        return False
    return _rewrite_statements(source, "_clean", remove_label)


def apply_correction(source, correction):
    """Actualizează un singur enunț după problem_id, fără a înlocui metadatele."""
    ref = json.loads(Path(correction).read_text(encoding="utf-8-sig"))
    if (not isinstance(ref, dict) or not isinstance(ref.get("problem_id"), str)
            or not ref["problem_id"].strip() or not isinstance(ref.get("statement"), str)
            or not ref["statement"].strip()):
        raise ValueError("Corecția trebuie să conțină o singură problemă cu problem_id și statement.")
    if "text_sha256" in ref and ref["text_sha256"] != statement_hash(ref["statement"]):
        raise ValueError("text_sha256 din corecție nu corespunde enunțului.")
    if "ocr_warnings" in ref and not isinstance(ref["ocr_warnings"], list):
        raise ValueError("Câmpul ocr_warnings trebuie să fie o listă.")

    def correct(row):
        if row.get("problem_id") != ref["problem_id"]:
            return False
        row["statement"] = ref["statement"]
        if "ocr_warnings" in ref:
            row["ocr_warnings"] = ref["ocr_warnings"]
        return True

    return _rewrite_statements(source, "_fixed", correct, single=True)


def collect(manifest, output, ocr, language, math_layout=False, ordered_math=False, expected=None):
    output = Path(output)
    with Path(manifest).open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream)
        if not reader.fieldnames or "url" not in reader.fieldnames:
            raise ValueError("Manifestul trebuie să conțină coloana url.")
        rows = list(reader)
    return _collect_rows(rows, output, ocr, language, math_layout, ordered_math, expected)


def _cached_url(url, raw, processed):
    if url not in processed:
        cache = raw / (digest(url.encode()) + ".url")
        if cache.exists():
            pdf = raw / (cache.read_text(encoding="ascii") + ".pdf")
        else:
            data, _, _ = fetch(url)
            if not data.startswith(b"%PDF-"):
                raise ValueError("Răspunsul primit nu este PDF.")
            sha = digest(data)
            pdf = raw / (sha + ".pdf")
            if not pdf.exists():
                pdf.write_bytes(data)
            cache.write_text(sha, encoding="ascii")
        processed[url] = pdf
    return processed[url]


def _local_files(source, output):
    """Inventariază intrările înainte de a crea dosarul de rezultate."""
    if source.is_file() and source.suffix.lower() in {".pdf", ".zip"}:
        return [source]
    if not source.is_dir():
        raise ValueError("Alege un PDF, un ZIP sau un dosar. Dezarhivează mai întâi fișierele RAR sau 7z.")
    exclude = output / "raw" if source == output else output
    files = []

    def traversal_error(error):
        raise error

    for folder, dirs, names in os.walk(source, onerror=traversal_error):
        root = Path(folder)
        dirs[:] = [d for d in dirs if root / d != exclude and d != "__MACOSX"
                   and not (root / d).is_symlink()
                   and not (hasattr(os.path, "isjunction") and os.path.isjunction(root / d))]
        for name in names:
            path = root / name
            if (path.suffix.lower() in {".pdf", ".zip"} and not name.startswith("._")
                    and not path.is_symlink() and path.is_file()):
                files.append(path)
    if not files:
        raise ValueError(f"Nu am găsit PDF-uri sau arhive ZIP în {source}.")
    # Prefer the loose PDF as provenance if an archive contains the same bytes.
    return sorted(files, key=lambda p: (p.suffix.lower(), p.as_posix().casefold(), p.as_posix()))


def _cache_local(stream, raw, *, zipped=False):
    """Copiază în blocuri. Numele de fișier din arhivă nu este folosit la scriere."""
    sha = hashlib.sha256()
    written = 0
    with tempfile.TemporaryDirectory(dir=raw) as tmp:
        staged = Path(tmp) / "input.pdf"
        with staged.open("wb") as target:
            chunk = stream.read(1024)
            if b"%PDF-" not in chunk:
                raise ValueError("Lipsește antetul PDF.")
            while chunk:
                written += len(chunk)
                if zipped and written > LIMIT:
                    raise ValueError("PDF de peste 40 MiB în ZIP. Dezarhivează-l și procesează-l separat.")
                target.write(chunk)
                sha.update(chunk)
                chunk = stream.read(1024 * 1024)
        pdf = raw / (sha.hexdigest() + ".pdf")
        if not pdf.exists():
            staged.replace(pdf)
    return pdf


LOCAL_ERRORS = (OSError, ValueError, RuntimeError, EOFError, zipfile.BadZipFile,
                zlib.error, lzma.LZMAError)


def _local_rows(files, root, raw, defaults):
    for path in files:
        origin = {"local_path": path.relative_to(root).as_posix()}
        try:
            if path.suffix.lower() == ".pdf":
                with path.open("rb") as stream:
                    pdf = _cache_local(stream, raw)
                yield {**defaults, "origin": origin, "pdf": pdf}
                continue
            with zipfile.ZipFile(path) as archive:
                members = [m for m in archive.infolist() if not m.is_dir()
                           and m.filename.lower().endswith(".pdf")
                           and not Path(m.filename).name.startswith("._")
                           and "__MACOSX" not in Path(m.filename).parts]
                if not members:
                    raise ValueError("Arhiva ZIP nu conține PDF-uri.")
                for member in sorted(members, key=lambda m: m.filename.casefold()):
                    entry = {**origin, "archive_member": member.filename}
                    try:
                        if member.file_size > LIMIT:
                            raise ValueError("PDF de peste 40 MiB în ZIP. Dezarhivează-l și procesează-l separat.")
                        with archive.open(member) as stream:
                            pdf = _cache_local(stream, raw, zipped=True)
                        yield {**defaults, "origin": entry, "pdf": pdf}
                    except LOCAL_ERRORS as error:
                        yield {"origin": entry, "error": str(error)}
        except LOCAL_ERRORS as error:
            yield {"origin": origin, "error": str(error)}


def _local_type(origin, pages, default):
    """Nu transforma baremele în enunțuri doar pentru că au titluri de probleme."""
    source = Path(origin["local_path"].replace("\\", "/"))
    path = Path(origin.get("archive_member", str(source)).replace("\\", "/"))
    key = re.compile(r"(?:^|[\W_])(?:barem(?:e|ul)?|solu[țţt]ii|rezolv[ăa]ri)(?=$|[\W_\d])", re.I)
    paper = re.compile(r"(?:^|[\W_])subiect(?:ul|e|ele)?(?=$|[\W_\d])", re.I)
    header = MARKER.split(pages[0], maxsplit=1)[0][:1500] if pages else ""
    if (key.search(path.stem) or any(key.fullmatch(part) for part in path.parts[:-1])
            or re.search(r"(?im)^\s*(?:bareme?|solu[țţt]ii|rezolv[ăa]ri)\b", header)):
        return "barem"
    if key.search(source.stem) and not paper.search(source.stem):
        return "barem"
    if default:
        return default
    if (paper.search(path.stem) or any(paper.fullmatch(part) for part in path.parts[:-1])
            or (paper.search(source.stem) and not key.search(source.stem))):
        return "subiect"
    if any(MARKER.search(page) for page in pages):
        return "subiect"
    numbers = [int(m[1]) for m in NUMERIC_MARKER.finditer(question_text(pages))]
    if len(numbers) >= 2 and numbers == list(range(1, len(numbers) + 1)):
        return "subiect"
    return None


def _existing_pdfs(output):
    """Validează fișierele înainte de adăugare și citește hash-urile locale și web."""
    documents = output / "documents.jsonl"
    problems = output / "problems.jsonl"
    if documents.exists() != problems.exists():
        raise ValueError("Pentru --append trebuie să existe împreună documents.jsonl și problems.jsonl.")
    hashes = set()
    add_newline = []
    for path in (documents, problems, output / "errors.jsonl"):
        if not path.exists():
            continue
        with path.open(encoding="utf-8-sig") as stream:
            for number, line in enumerate(stream, 1):
                try:
                    row = json.loads(line)
                except json.JSONDecodeError as error:
                    raise ValueError(f"{path}, rândul {number}: {error.msg}") from error
                if not isinstance(row, dict):
                    raise ValueError(f"{path}, rândul {number}: JSONL incomplet.")
                if not line.endswith("\n"):
                    add_newline.append(path)
                if path == documents:
                    if not re.fullmatch(r"[a-f0-9]{64}", str(row.get("sha256"))):
                        raise ValueError(f"{path}, rândul {number}: lipsește hash-ul PDF.")
                    hashes.add(row["sha256"])
    # An otherwise valid JSONL may have been saved without a final newline.
    for path in add_newline:
        with path.open("a", encoding="utf-8") as stream:
            stream.write("\n")
    return hashes


def collect_local(source, output, ocr=False, language="ron+eng", math_layout=False,
                  ordered_math=False, expected=None, *, append=False, document_type=None,
                  source_page=None):
    """Colectează dintr-un PDF, un ZIP sau un dosar recursiv. Returnează True la erori."""
    source = Path(source).expanduser().resolve(strict=True)
    output = Path(output).expanduser().resolve()
    if document_type not in (None, "subiect", "barem"):
        raise ValueError("Tipul documentului trebuie să fie subiect sau barem.")
    if ordered_math and math_layout:
        raise ValueError("Alege un singur mod de extragere matematică.")
    if expected is not None and (not ordered_math or expected < 1):
        raise ValueError("Numărul așteptat trebuie să fie pozitiv și cere --ordered-math.")
    files = _local_files(source, output)
    if not append and any((output / name).exists() for name in
                          ("documents.jsonl", "problems.jsonl", "errors.jsonl")):
        raise FileExistsError("Rezultate existente. Folosește --append sau un dosar nou.")
    defaults = {"document_type": document_type, "source_page": source_page}
    root = source if source.is_dir() else source.parent
    rows = _local_rows(files, root, output / "raw", defaults)
    return _collect_rows(rows, output, ocr, language, math_layout, ordered_math, expected,
                         local=True, append=append)


def _collect_rows(rows, output, ocr, language, math_layout, ordered_math, expected,
                  *, local=False, append=False):
    raw = output / "raw"
    raw.mkdir(parents=True, exist_ok=True)
    processed = {}
    seen = _existing_pdfs(output) if append else set()
    native_text = ordered_math or (local and not math_layout and shutil.which("pdftotext") is None)
    failed = total = duplicates = 0
    mode = "a" if append else "w"
    with (
        (output / "documents.jsonl").open(mode, encoding="utf-8") as documents,
        (output / "problems.jsonl").open(mode, encoding="utf-8") as problems,
        (output / "errors.jsonl").open(mode, encoding="utf-8") as errors,
    ):
        for line, row in enumerate(rows, 2):
            total += 1
            metadata = {key: (row.get(key) or "").strip() for key in FIELDS}
            origin = row["origin"] if local else {}
            location = origin if local else {"line": line, "url": metadata["url"]}
            try:
                if local:
                    if "error" in row:
                        raise ValueError(row["error"])
                    pdf = row["pdf"]
                    if pdf.stem in seen:
                        duplicates += 1
                        continue
                    seen.add(pdf.stem)
                else:
                    pdf = _cached_url(metadata["url"], raw, processed)
                pages = extract(pdf, ocr, language, math_layout, native_text=native_text)
                extracted = metadata_from_pdf(pages)
                if local:
                    inferred = _local_type(origin, pages, extracted.get("document_type") or metadata["document_type"])
                    if inferred:
                        extracted["document_type"] = inferred
                    if pages and EXAM_FOOTER.search(pages[-1]):
                        extracted.setdefault("language", "ro")
                    if not extracted.get("grades"):
                        name = origin.get("archive_member", origin["local_path"])
                        grade = re.search(r"(?i)(?:^|[\W_])clasa[\W_]*0*([1-9]|1[0-2])(?=$|[\W_])", name)
                        if grade:
                            extracted["grades"] = grade[1]
                metadata = {
                    key: extracted.get(key) or value or None for key, value in metadata.items()
                }
                missing_metadata = [
                    key for key in FIELDS if key != "source_page" and metadata[key] is None
                    and not (local and key == "url")
                ]
                source_id = pdf.stem if local else digest(json.dumps(metadata, sort_keys=True).encode())
                metadata.update(origin)
                segments = []
                extraction_note = {}
                if metadata["document_type"] == "subiect":
                    try:
                        if ordered_math:
                            pages, segments = extract_ordered(pdf, expected)
                        else:
                            segments = list(candidates(pages, math_layout))
                            if local and not segments:
                                raise ValueError("Nu am găsit titluri de probleme în acest PDF.")
                    except (OSError, ValueError, RuntimeError) as error:
                        # Keep the original pages for review. Never publish partial segments.
                        extraction_note["extraction_error"] = str(error)
                elif local and metadata["document_type"] is None:
                    extraction_note["extraction_error"] = (
                        "Tip necunoscut. Verifică PDF-ul sau folosește --document-type subiect pentru subiecte."
                    )
                elif ordered_math and metadata["document_type"] is None:
                    extraction_note["extraction_error"] = (
                        "Nu am identificat tipul documentului. Verifică PDF-ul și completează "
                        "document_type în CSV (de exemplu subiect sau barem)."
                    )
                if extraction_note:
                    failed += 1
                    emit(errors, {**location, "error": extraction_note["extraction_error"]})
                emit(documents, {
                    **metadata, "source_id": source_id, "sha256": pdf.stem,
                    "raw_path": str(pdf.relative_to(output)),
                    "pages": pages,
                    "empty_pages": [i for i, page in enumerate(pages, 1) if not page.strip()],
                    "candidate_count": len(segments), "review_status": "needs_review",
                    "missing_metadata": missing_metadata, **extraction_note,
                })
                for segment in segments:
                    emit(problems, {
                        **metadata, **segment, "source_id": source_id,
                        "missing_metadata": missing_metadata,
                        "problem_id": f"{source_id}:{segment['ordinal']}",
                        "text_sha256": statement_hash(segment["statement"]),
                        "review_status": "needs_review",
                        "math_review_required": ordered_math or math_layout or metadata["subject"] in {
                            "matematică", "fizică", "chimie"
                        },
                    })
            except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
                failed += 1
                emit(errors, {**location, "error": str(error)})
    if local:
        print(f"{total} intrări locale, {duplicates} duplicate ignorate, {failed} erori. Rezultate în {output}")
    else:
        print(f"{total} rânduri procesate, {failed} erori. Rezultate în {output}")
    return bool(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    scan = commands.add_parser("discover", help="Inventariază linkuri PDF dintr-o pagină HTML.")
    scan.add_argument("url")
    scan.add_argument("manifest", type=Path)
    strip = commands.add_parser("strip-labels", help="Elimină titlurile dintr-o copie JSONL, fără OCR.")
    strip.add_argument("input", type=Path, help="Fișier JSONL sau dosar cu problems.jsonl.")
    rehash = commands.add_parser("rehash", help="Recalculează text_sha256 într-o copie JSONL, fără OCR.")
    rehash.add_argument("input", type=Path, help="Fișier JSONL editat sau dosar cu problems.jsonl.")
    fix = commands.add_parser("apply-correction", help="Corectează un enunț după problem_id într-o copie JSONL.")
    fix.add_argument("input", type=Path, help="Fișier JSONL sau dosar cu problems.jsonl.")
    fix.add_argument("correction", type=Path, help="Fișier JSONL cu un singur enunț corectat.")
    run = commands.add_parser("collect", help="Descarcă și procesează PDF-urile din CSV.")
    run.add_argument("manifest", type=Path)
    local = commands.add_parser("collect-local", help="Procesează un PDF, un ZIP sau un dosar cu subdosare.")
    local.add_argument("source", type=Path, help="PDF, arhivă ZIP sau dosar local.")
    local.add_argument("--append", action="store_true", help="Adaugă doar PDF-urile noi la rezultatele existente.")
    local.add_argument("--document-type", choices=("subiect", "barem"), help="Tip implicit pentru documentele fără tip în antet.")
    local.add_argument("--source-page", help="Pagina de proveniență a setului local (opțional).")
    for command in (run, local):
        command.add_argument("output", type=Path)
        command.add_argument("--ocr", action="store_true", help="Aplică Tesseract paginilor fără text. Pentru OCR ordonat, titlurile trebuie să fie selectabile.")
        modes = command.add_mutually_exclusive_group()
        modes.add_argument("--math-layout", action="store_true", help="Detectează exponenți și indici numerici din poziția textului (PyMuPDF).")
        modes.add_argument("--ordered-math", action="store_true", help="Păstrează cuvintele și unghiurile din PDF și inserează formulele LaTeX de la Pix2Text.")
        command.add_argument("--ocr-lang", default="ron+eng")
    single = commands.add_parser("extract", help="Extrage un PDF local în Markdown cu Pix2Text, în ordinea titlurilor.")
    single.add_argument("pdf", type=Path)
    single.add_argument("output", type=Path, help="Fișier Markdown nou.")
    for command in (run, local, single):
        command.add_argument("--expected", type=int, help="Număr de probleme așteptat per subiect (opțional, OCR ordonat).")
    args = parser.parse_args()
    if args.command in {"strip-labels", "apply-correction", "rehash"}:
        try:
            if args.command == "apply-correction":
                apply_correction(args.input, args.correction)
            elif args.command == "rehash":
                rehash_statements(args.input)
            else:
                strip_labels(args.input)
        except FileExistsError as error:
            parser.exit(1, f"Fișierul {error.filename} există deja. Nu a fost modificat.\n")
        except (OSError, ValueError) as error:
            parser.exit(1, f"Conversia a eșuat: {error}\n")
        return 0
    if args.command == "discover":
        try:
            discover(args.url, args.manifest)
        except FileExistsError:
            parser.exit(1, f"Fișierul {args.manifest} există deja. Folosește alt nume.\n")
        except (OSError, ValueError) as error:
            parser.exit(1, f"Nu am putut citi pagina sau salva lista: {error}\n")
        return 0
    ordered = args.command == "extract" or args.ordered_math
    if args.expected is not None and (not ordered or args.expected < 1):
        parser.error("--expected cere OCR ordonat și un număr pozitiv de probleme.")
    if ordered:
        try:
            import pymupdf
            from PIL import Image
            from pix2text.text_formula_ocr import TextFormulaOCR
        except (ImportError, OSError) as error:
            parser.exit(1, f"Pentru OCR ordonat, rulează cu Python din mediul Pix2Text (.venv-p2t): {error}\n")
    if args.command == "extract":
        if args.output.exists():
            parser.exit(1, f"Fișierul {args.output} există deja. Folosește alt nume.\n")
        try:
            pages, segments = extract_ordered(args.pdf, args.expected)
            args.output.parent.mkdir(exist_ok=True, parents=True)
            with args.output.open("x", encoding="utf-8") as stream:
                stream.write("\n\n".join(pages) + "\n")
        except (OSError, ValueError, RuntimeError) as error:
            parser.exit(1, f"Extragerea a eșuat: {error}\n")
        print(f"{len(segments)} probleme în {args.output}")
        return 0
    if args.math_layout:
        try:
            import fitz
        except ImportError:
            parser.exit(1, "Pentru --math-layout, instalează PyMuPDF: python -m pip install pymupdf\n")
    if args.command == "collect-local":
        try:
            return collect_local(args.source, args.output, args.ocr, args.ocr_lang, args.math_layout,
                                 args.ordered_math, args.expected, append=args.append,
                                 document_type=args.document_type, source_page=args.source_page)
        except (OSError, ValueError) as error:
            parser.exit(1, f"Colectarea locală a eșuat: {error}\n")
    return collect(args.manifest, args.output, args.ocr, args.ocr_lang, args.math_layout,
                   ordered_math=args.ordered_math, expected=args.expected)


if __name__ == "__main__":
    raise SystemExit(main())
