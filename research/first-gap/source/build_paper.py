"""Typeset the first-gap paper with Tectonic, ReportLab 4 and pypdf 6."""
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
HEADINGS = (
    "Two first gaps", "The construction", "The finite exclusion", "Reproducing the result",
)


def graph_margins(c, page):
    c.setStrokeColor(HexColor("#abc1bb"))
    c.setLineWidth(0.6)
    for y in (740, 51):
        c.line(LEFT, y, RIGHT, y)
    c.setFillColor(GREEN)
    c.setFont("Helvetica-Bold", 8.2)
    c.drawString(LEFT, 748.5, "THE FIRST GAP ON 16 POINTS")
    c.setFillColor(GRAY)
    c.setFont("Helvetica", 8.4)
    c.drawRightString(RIGHT, 748.5, AUTHOR)
    c.drawString(LEFT, 36.5, "Research paper     /     " + DATE)
    c.setFillColor(GREEN)
    c.setFont("Helvetica-Bold", 8.4)
    c.drawRightString(RIGHT, 36.5, f"{page}   /   {len(HEADINGS)}")

    if page == 1:
        draw_order(c)


def draw_order(c):
    # Hasse diagram. Relabel the horizontal positions to separate the branches.
    xy = {i: (89 + j*39.5, 111) for j,i in enumerate((0,1,2,9,10,3,4,5,8,6,7))}
    xy.update({11:(142,157),12:(283,157),13:(464,157),14:(384,157),
               15:(521,157),16:(306,202)})
    for i,mask in enumerate((1543,1592,192,1280,0),11):
        c.setStrokeColor(HexColor("#69908A"))
        c.setLineWidth(.85)
        for j in range(11):
            if (mask >> j) & 1:
                c.line(*xy[i],*xy[j])
        c.setStrokeColor(HexColor("#BC8638"))
        c.line(*xy[i],*xy[16])
    for i,(x,y) in xy.items():
        c.setFillColor(GREEN if i < 16 else HexColor("#985300"))
        c.circle(x,y,8,fill=1,stroke=0)
        c.setFillColor(HexColor("#FFFFFF"))
        c.setFont("Helvetica-Bold",8.3)
        c.drawCentredString(x,y-2.85,str(i))
    c.setFillColor(GRAY)
    c.setFont("Helvetica",9.4)
    c.drawString(LEFT,76,"Figure 1.   The 6,910-ideal order in green. Adding the greatest point 16 gives one more ideal.")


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


def build_graph(cached):
    source = typeset("FirstGap", cached)
    if len(source.pages) != len(HEADINGS):
        raise RuntimeError("Expected a four-page paper.")
    writer = PdfWriter()
    for number, page in enumerate(source.pages, 1):
        add_margins(writer.add_page(page), number, graph_margins)
    root = writer.add_outline_item(
        "The first gap on 16 points", 0, bold=True
    )
    for index, heading in enumerate(HEADINGS):
        writer.add_outline_item(heading, index, parent=root)
    writer.add_metadata({
        "/Title": source.metadata.title,
        "/Author": AUTHOR,
        "/Subject": "Graphs and topologies",
    })
    writer.write(OUTPUT / "FirstGap.pdf")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true")
    OUTPUT.mkdir(exist_ok=True)
    logging.getLogger("pypdf").setLevel(logging.ERROR)
    build_graph(parser.parse_args().cached)
    print(OUTPUT / "FirstGap.pdf")
