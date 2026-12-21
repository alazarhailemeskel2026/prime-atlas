"""Typeset the paper on Sun’s Conjecture 8.1 with Tectonic, ReportLab 4 and pypdf 6."""
import argparse
from io import BytesIO
import logging
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

SOURCE = Path(__file__).resolve().parent
OUTPUT = SOURCE / "build"
AUTHOR = "Alazar Hailemeskel"
DATE = "21 December 2026"
LEFT, RIGHT = 70.6, 541.4
GREEN = HexColor("#00645d")
GRAY = HexColor("#405454")
HEADINGS = ("The four classes", "The infinite family and verification")


def paper_margins(c, page):
    c.setStrokeColor(HexColor("#abc1bb"))
    c.setLineWidth(0.6)
    for y in (740, 51):
        c.line(LEFT, y, RIGHT, y)
    c.setFillColor(GREEN)
    c.setFont("Helvetica-Bold", 8.2)
    c.drawString(LEFT, 748.5, "QUADRATIC FORMS")
    c.setFillColor(GRAY)
    c.setFont("Helvetica", 8.4)
    c.drawRightString(RIGHT, 748.5, AUTHOR)
    c.drawString(LEFT, 36.5, "Research manuscript     /     " + DATE)
    c.setFillColor(GREEN)
    c.setFont("Helvetica-Bold", 8.4)
    c.drawRightString(RIGHT, 36.5, f"{page}   /   {len(HEADINGS)}")


def add_margins(page, number, draw):
    stream = BytesIO()
    canvas = Canvas(stream, pagesize=(612, 792), invariant=1)
    draw(canvas, number)
    canvas.showPage()
    canvas.save()
    stream.seek(0)
    page.merge_page(PdfReader(stream).pages[0])


def typeset(stem, cached):
    with TemporaryDirectory() as work:
        command = ["tectonic", "--keep-logs", "--outdir", work]
        if cached:
            command.append("--only-cached")
        subprocess.run([*command, stem + ".tex"], cwd=SOURCE, check=True)
        log = (Path(work) / (stem + ".log")).read_text(encoding="utf8", errors="replace")
        if "Overfull" in log or "Missing character:" in log:
            raise RuntimeError(f"Check the typesetting of {stem}.tex")
        return PdfReader(BytesIO((Path(work) / (stem + ".pdf")).read_bytes()))


def build_paper(cached):
    source = typeset("Sun81", cached)
    if len(source.pages) != len(HEADINGS):
        raise RuntimeError("Expected a two-page paper.")
    writer = PdfWriter()
    for number, page in enumerate(source.pages, 1):
        add_margins(writer.add_page(page), number, paper_margins)
    root = writer.add_outline_item(
        "A counterexample to Sun’s Conjecture 8.1", 0, bold=True
    )
    for index, heading in enumerate(HEADINGS):
        writer.add_outline_item(heading, index, parent=root)
    writer.add_metadata({
        "/Title": source.metadata.title,
        "/Author": AUTHOR,
        "/Subject": "Algebraic number theory and binary quadratic forms",
    })
    writer.write(OUTPUT / "Sun81.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="use cached Tectonic files only")
    args = parser.parse_args()
    logging.getLogger("pypdf").setLevel(logging.ERROR)
    OUTPUT.mkdir(exist_ok=True)
    build_paper(args.cached)
    print(OUTPUT / "Sun81.pdf")
