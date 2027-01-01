"""Separate the two angular parity classes and show their exact flag labels."""
from math import sin,cos,pi
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import os
base=Path(__file__).resolve().parent
for name,fn in [('A','arial.ttf'),('B','arialbd.ttf')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(os.environ['WINDIR'])/'Fonts'/fn)))
c=Canvas(str(base/'flags.pdf'),pagesize=(465,178),invariant=1,pageCompression=1)
c.setTitle('Angular flags in the registered octads')
c.setAuthor('AI-assisted diagram for SRG Paper III-A')
slots={(8*j+3*k)%24:8*j+(k^(k>>1)) for j in range(3) for k in range(8)}
def label(x,y,text,size=10,col='#132D41',font='B'):
    c.setFillColor(HexColor(col));c.setFont(font,size)
    c.drawCentredString(x,y,text)
def dot(x,y,r,col):
    c.setFillColor(HexColor(col))
    c.circle(x,y,r,fill=1,stroke=0)
for i,color,cx,tint in [(0,'#006B66',114,'#e9f5f3'),(1,'#9c441f',351,'#fcf0e7')]:
    cy=88
    c.setLineWidth(1.3);c.setStrokeColor(HexColor(color));c.circle(cx,cy,66,stroke=1,fill=0)
    dot(cx,cy,47,tint)
    for n in range(i,24,2):
        a=n*pi/12
        dot(cx+66*cos(a),cy+66*sin(a),3.15,color)
        label(cx+80*cos(a),cy+80*sin(a)-3.1,str(slots[n]),10,color)
    label(cx,cy+15,('EVEN','ODD')[i]+' SLOTS',9,color)
    label(cx,cy-6,'−12',19,color)
    label(cx,cy-21,('0° + 30° × r','15° + 30° × r')[i],9,'#415c6e','A')
label(232.5,98,'SUM',9,'#415c6e')
label(232.5,76,'−24',19)
c.showPage()
c.save()
