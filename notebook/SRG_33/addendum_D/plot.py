"""Vector figure for the finite search. Run beside gpu.csv."""
from pathlib import Path
import csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as C
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
fonts.registerFont(TTFont('A','C:/Windows/Fonts/arial.ttf'))
fonts.registerFont(TTFont('B','C:/Windows/Fonts/arialbd.ttf'))
rows = [[float(z) for z in r] for r in list(csv.reader(Path('gpu.csv').read_text().splitlines()))[1:]]
assert len(rows)==201
p=Canvas('scale.pdf',pagesize=(490,203),invariant=1)
dark='#132d41';gray='#466170';teal='#006b66';rust='#ac421f'
def text(x,y,s,size=10,col=gray,weight='A',align='left'):
    p.setFillColor(C(col));p.setFont(weight,size)
    getattr(p,{'left':'drawString','center':'drawCentredString','right':'drawRightString'}[align])(x,y,s)
def line(x,y,u,v,col,w=1):
    p.setLineWidth(w);p.setStrokeColor(C(col));p.line(x,y,u,v)
def X(x):return 37+(x-20000)*403/50000
def Y(y):return 42+132*(y-1.6)/4.05
text(0,190,'Partial logarithmic derivative',11,dark,'B')
for i in range(2,6):
    line(37,Y(i),440,Y(i),'#d8e3e4',.65);text(25,Y(i)-3,str(i),10,gray,'A','right')
for i in range(2,8):
    text(X(10000*i),25,str(10*i)+',000',9,gray,'A','center')
line(37,42,440,42,gray,.7)
for series,col,s in [(1,rust,'D'),(2,teal,'Smooth'),(3,dark,'Target*')]:
    q=p.beginPath()
    for i,row in enumerate(rows):
        (q.lineTo if i else q.moveTo)(X(row[0]),Y(row[series]))
    p.setStrokeColor(C(col));p.setLineWidth(2);p.drawPath(q)
    text(447,Y(rows[-1][series])-3,s,10,col,'B')
x=X(42000)
p.setDash(3,3);line(x,42,x,174,gray,.75);p.setDash()
for s,col in [(1,rust),(2,teal),(3,dark)]:
    p.setFillColor(C(col));p.setStrokeColor(C('#ffffff'));p.circle(x,Y(rows[88][s]),3.5,fill=1)
text(x,177,'42,000',9,gray,'B','center')
text(240,4,'Scale x on the positive real axis',10,dark,'A','center')
p.save()
