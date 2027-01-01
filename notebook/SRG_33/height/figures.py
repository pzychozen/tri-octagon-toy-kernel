"""Produce the two vector figures with ReportLab. Prebuilt figures are included."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import atan2, degrees
from pathlib import Path
import os
os.chdir(Path(__file__).resolve().parent)
ink='#122D41'; teal='#006B66'; gold='#A04721'; grey='#476070'; thin='#B2C8CD'; tint='#EDF6F5'; white='#FFFFFF'
def seg(a,b,col=ink,lw=1,dash=None):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
    c.setDash(dash or [])
    c.line(*a,*b);c.setDash([])
def dot(x,y,col,r=3.9):
    c.setFillColor(HexColor(col));c.setStrokeColor(HexColor(white));c.setLineWidth(1.1);c.circle(x,y,r,fill=1,stroke=1)
def label(x,y,val,size=10,color=ink,align='c',bold=False,angle=0):
    c.saveState();c.translate(x,y);c.rotate(angle)
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.setFillColor(HexColor(color));{'c':c.drawCentredString,'l':c.drawString,'r':c.drawRightString}[align](0,0,val)
    c.restoreState()
def semicirc(r,col):
    c.setStrokeColor(HexColor(col));c.setLineWidth(1.85)
    c.arc(x0-r*d,y0-r*d,x0+r*d,y0+r*d,0,180)
c=Canvas('height.pdf',pagesize=(468,217),invariant=1);c.setTitle('The same height on two semicircles')
d=2.80;x0=234;y0=24;y1=y0+33*d
seg((x0,y0),(x0,y1),thin,.7,[2,3]);seg((x0,y1+30),(x0,211),thin,.7,[2,3])
seg((x0-65*d-12,y0),(x0+65*d+12,y0),ink,1)
seg((x0-56*d,y0),(x0-56*d,y1),thin,.9,[3,2])
seg((x0+56*d,y0),(x0+56*d,y1),thin,.9,[3,2])
semicirc(65,teal);semicirc(33,gold)
seg((26,y1),(442,y1),grey,1,[4,3])
for x,sign in [(-65,'-65'),(-56,'-56'),(-33,'-33'),(0,'0'),(33,'33'),(56,'56'),(65,'65')]:
    seg((x0+d*x,y0-3),(x0+d*x,y0+3),ink,.75)
    label(x0+d*x,y0-15,sign,9,grey)
for x,nam,co in [(-56,'(9, 121)',teal),(0,'(33, 33)',gold),(56,'(121, 9)',teal)]:
    xx=x0+x*d;dot(xx,y1,co,4.6)
    label(xx+(52 if x<0 else -52 if x>0 else 0),y1+13,nam,11,co,'c',True)
label(459,y0-3,'X',10,ink,'r',True)
label(27,y1+7,'H = 33',10,ink,'l',True)
label(264,174,'R = 65',10,teal,'l',True)
label(248,70,'R = 33',10,gold,'l',True)
seg((x0,y0),(x0+56*d,y1),teal,.7,[2,2])
c.showPage();c.save()

c=Canvas('shifts.pdf',pagesize=(468,174),invariant=1);c.setTitle('Which translations preserve a tie?')
x0,y0=29,20;w=144
c.setFillColor(HexColor('#F2F7F8'));c.rect(x0,y0,w,w,stroke=0,fill=1)
for j in (1,2,3):
    xx=x0+w*j/4;yy=y0+w*j/4
    seg((xx,y0),(xx,y0+w),thin,.42)
    seg((x0,yy),(x0+w,yy),thin,.42)
seg((x0,y0),(x0,y0+w+4),ink);seg((x0,y0),(x0+w+6,y0),ink)
label(x0-11,y0+144,'t',11,ink,'c',True);label(x0+w+9,10,'s',11,ink,'c',True)
label(x0-7,8,'0',9,grey)
for dx,dy,co in [(3/11,1,teal),(1,1,grey),(1,3/11,gold)]:
    seg((x0,y0),(x0+w*dx,y0+w*dy),co,1.7)
    dot(x0+w*dx*0.8,y0+w*dy*0.8,co,3.5)
dot(x0,y0,ink,4.6)
for i,(name,v,col) in enumerate([('t = (11/3)s','Left and middle agree',teal),('t = s','Left and right agree',grey),('t = (3/11)s','Middle and right agree',gold)]):
    y=144-i*29
    seg((203,y+3),(219,y+3),col,1.8)
    label(226,y,name,10,col,'l',True)
    label(297,y,v,10,ink,'l')
label(202,52,'Only the origin keeps all three together.',11,ink,'l',True)
label(202,35,'Every point off the three rays gives three',10,grey,'l')
label(202,21,'distinct readings of the squared height.',10,grey,'l')
c.showPage();c.save()
