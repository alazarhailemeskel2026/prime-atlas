"""Optional running heads and folios. Run after typesetting the main .tex file."""
from io import BytesIO
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import sys,logging
logging.getLogger('pypdf').setLevel(logging.ERROR)
from pypdf import PdfReader,PdfWriter
body=Path(sys.argv[1])
short=sys.argv[2]
r=PdfReader(body)
w=PdfWriter()
for i,p in enumerate(r.pages,1):
    wi=float(p.mediabox.width)
    h=float(p.mediabox.height)
    t=BytesIO()
    c=canvas.Canvas(t,pagesize=(wi,h),invariant=1)
    l=70.6
    c.setStrokeColor(HexColor('#abc1bb'))
    c.setLineWidth(.5)
    c.line(l,h-52,wi-l,h-52)
    c.setFont("Helvetica-Bold",8.2)
    c.setFillColor(HexColor('#00645D'))
    c.drawString(l,h-43.5,short.upper())
    c.setFillColor(HexColor('#465C5C'))
    c.setFont("Helvetica",8.4)
    c.drawRightString(wi-l,h-43.5,'Alazar Hailemeskel')
    c.line(l,51,wi-l,51)
    c.drawString(l,36.5,"Research manuscript     /     21 December 2026")
    c.setFont("Helvetica-Bold",8.4)
    c.drawRightString(wi-l,36.5,f"{i}   /   {len(r.pages)}")
    c.showPage()
    c.save()
    t.seek(0)
    p.merge_page(PdfReader(t).pages[0])
    w.add_page(p)
w.add_metadata({'/Title':r.metadata.title, '/Author':'Alazar Hailemeskel','/Subject':short})
dest=body.parent/(body.stem+'-folios.pdf')
with open(dest,'wb') as f:w.write(f)
n=PdfReader(dest)
for i,p in enumerate(n.pages):
    txt=p.extract_text()
    assert 'Alazar Hailemeskel' in txt and 'Research manuscript' in txt
    print(i+1,len(txt),txt[:46].strip(),len(p.get('/Annots',[])))
print(n.metadata.title)
