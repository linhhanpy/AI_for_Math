"""Build the vector illustration for the quadratic example. Run with Python and ReportLab."""
from pathlib import Path
from math import log,exp
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont('DejaVu','/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'))
doc=canvas.Canvas(str(Path(__file__).resolve().parents[1] / 'paper' / 'divisor.pdf'),pagesize=(470,150),invariant=1)
doc.setTitle("Holding the cofactor fixed")
def E(k,p):
    ds=[d for d in range(1,k+1) if k%d==0]
    u=2*sum(log(d)*log((k//d)*p) for d in ds)/(len(ds)*log(k*p))
    return u*exp(-u)
def label(x,y,t,color,align=False):
    doc.setFillColor(HexColor(color))
    doc.setFont('DejaVu',8.25)
    (doc.drawCentredString if align else doc.drawString)(x,y,t)
navy='#142f48'
muted='#476174'
def xp(k): return 32+37*(k-1)
def yp(value):return 22+240*value
for j in range(5):
    doc.setLineWidth(.48)
    doc.setStrokeColor(HexColor('#cddadd'))
    doc.line(28,yp(j/10),444,yp(j/10))
    label(10,yp(j/10)-3,str(j/10),muted,True)
for k in range(1,13):
    label(xp(k),8,str(k),muted,True)
label(453,8,'k',navy,True)
for p,clr,txt,lx,symbol in [(101,'#ce6a2a','W(101k)',36,1),(1000000007,'#006d68','W(1 000 000 007k)',156,2),(0,navy,'log(k) / k',343,0)]:
    doc.setLineWidth(1.4)
    doc.setStrokeColor(HexColor(clr))
    doc.setFillColor(HexColor(clr))
    if symbol==0: doc.setDash(3,2)
    doc.line(lx,136,lx+17,136)
    label(lx+23,133,txt,clr)
    xy=[(xp(k),yp(E(k,p) if p else log(k)/k)) for k in range(1,13)]
    doc.lines([(*a,*b) for a,b in zip(xy,xy[1:])])
    doc.setDash()
    for x,y in xy:
        if symbol==1:doc.rect(x-1.75,y-1.75,3.5,3.5,fill=1,stroke=0)
        else:doc.circle(x,y,1.85,fill=1,stroke=0)
doc.showPage()
doc.save()
