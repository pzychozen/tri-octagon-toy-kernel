"""Deterministic vector figures for Paper III. Run with assertions on."""
from math import sqrt,isqrt
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import os
os.chdir(Path(__file__).resolve().parent)
assert __debug__
for name,fn in [('A','arial.ttf'),('B','arialbd.ttf')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(os.environ['WINDIR'])/'Fonts'/fn)))
ink='#132D41'; sea='#006B66'; rust='#9C441F'; gray='#415C6E'
teal='#E4F3F0'; warm='#F9EDE3'; rule='#B7CCCE'; white='#FFFFFF'
def start(name,h):
    global c
    c=Canvas(name+'.pdf',pagesize=(480,h),invariant=1,pageCompression=1)
    c.setTitle('SRG Paper III / '+name)
    c.setAuthor('Hilmir Frímann Halldórsson · AI-assisted figure')
    c.setLineCap(1);c.setLineJoin(1)
def line(x,y,u,v,col=rule,w=.8,dash=None):
    c.setStrokeColor(color(col));c.setLineWidth(w);c.setDash(dash or [])
    c.line(x,y,u,v);c.setDash()
def text(x,y,s,col=ink,f=10,bold=False,align='center'):
    c.setFillColor(color(col));c.setFont('B' if bold else 'A',f)
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[align](x,y,str(s))
def dot(x,y,r,col):
    c.setFillColor(color(col));c.circle(x,y,r,fill=1,stroke=0)
def arc(x,y,r,col,w=1.8):
    c.setStrokeColor(color(col));c.setLineWidth(w)
    c.arc(x-r,y-r,x+r,y+r,0,180)
def rect(x,y,w,h,col):
    c.setFillColor(color(col));c.roundRect(x,y,w,h,3,fill=1,stroke=0)
def done():
    c.showPage();c.save()
def split():
    start('split',200)
    x=240;y=37;r=150;a=150-90;b=150+90
    assert sqrt(a*b)==120
    line(52,y,428,y,ink,1);line(x,y-5,x,y+r+7)
    arc(x,y,r,sea)
    line(150,y,150,y+120,rust,1.7);line(150,y+120,x,y,ink,1.25)
    line(150,y+9,159,y+9,rust);line(159,y+9,159,y,rust)
    line(150,y+120,406,y+120,rule,1,[3,3])
    dot(x,y,3,ink);dot(150,y+120,4,rust);dot(150,y,2.5,rust)
    text(133,93,'H',rust,13,True);text(177,87,'R',ink,13,True)
    text(150,21,'X',rust,11,True);text(240,21,'0',ink,11,True)
    text(91,21,'−R',gray);text(390,21,'+R',gray)
    text(370,164,'Height reading',sea,10,True)
    for x0,x1,label in [(90,150,'a'),(150,390,'b')]:
        line(x0,8,x1,8);line(x0,4,x0,12,gray);line(x1,4,x1,12,gray)
        u=(x0+x1)/2;rect(u-9,1,18,14,white);text(u,4,label,ink,12,True)
    done()
def circles():
    start('first',244)
    x=240;y=29;s=3.02
    line(17,y,463,y,gray);line(x,y-4,x,y+65*s+9,rule)
    for r,col in [(65,rust),(33,sea)]:arc(x,y,r*s,col,2)
    h=y+33*s
    line(15,h,464,h,ink,.95,[3,3])
    for u,lab,col in [(-56,'(9, 121)',rust),(0,'(33, 33)',sea),(56,'(121, 9)',rust)]:
        xx=x+s*u
        if u:line(xx,y,xx,h,col,1,[3,3])
        dot(xx,h,4.1,col)
        if u:
            text(xx+(10 if u<0 else -10),h-17,lab,col,10,True,'left' if u<0 else 'right')
        else:
            rect(xx-23,h-21,46,13,white)
            text(xx,h-18,lab,col,10,True)
        text(xx,12,str(u).replace('-','−') if u<=0 else '+56',ink,10,True)
    text(16,h+8,'H = 33',ink,10,True,'left')
    text(457,14,'X',gray,11,True)
    text(341,218,'R = 65',rust,11,True)
    text(273,67,'R = 33',sea,11,True)
    xg=x+13;target=y+65*s
    line(xg,h,xg,target,gray,.9)
    for z in (h,target):line(xg-5,z,xg+5,z,gray,.9)
    text(xg+8,(target+h)/2-4,'32',ink,11,True,'left')
    done()
def widths():
    start('room',119)
    for index,(height,col) in enumerate([(25,gray),(33,sea),(41,rust)]):
        y=91-index*35
        edge=(height**2+81)/18
        a=80+4.24*(height-22);b=80+4.24*(edge-22)
        text(6,y-3,'H = '+str(height),col,11,True,'left')
        line(a,y,b,y,col,2.8);dot(a,y,3.4,col);dot(b,y,3.4,col)
        text(a-6,y-3,height,ink,9,False,'right')
        label=str(int(edge)) if edge.is_integer() else f'{edge:.2f}'
        text(b+6,y-3,label,ink,9,False,'left')
        if height==33:
            text((a+b)/2,y+7,'one required gap',sea,10,True)
    text(477,108,'Radius R',gray,9,True,'right')
    done()
def bands():
    start('bands',182)
    qs=sorted({a*b for a in range(9,34,8) for b in range(a,1090//a+1,8) if a*b<=1089})
    assert len(qs)==24 and qs[11]==625 and qs[-1]==1089
    for j,(title,bg,col) in enumerate([('01–12     Through the summit at 25',teal,sea),('13–24     Above 25 through 33',warm,rust)]):
        x=4+j*243
        text(x,164,title,col,11,True,'left')
        for a,q in enumerate(qs[12*j:12*j+12]):
            u=x+57*(a%4);v=116-45*(a//4)
            final=a==11
            rect(u,v,52,39,col if final else bg)
            fg=white if final else col
            text(u+5,v+25,f'{1+12*j+a:02}',fg,8,False,'left')
            text(u+26,v+9,q,white if final else ink,12,True)
            if isqrt(q)**2==q:dot(u+43,v+28,2.4,fg)
    text(4,5,'Each cell gives the exact squared height.',gray,9,False,'left')
    text(473,5,'A dot marks an integer height.',gray,9,False,'right')
    done()
def lattice():
    start('lattice',147)
    scale=24
    X=lambda n:66+scale*(n-1)
    Y=lambda m:38+scale*(m-1)
    for i in range(1,16):
        text(X(i),17,i,gray,9)
        for j in range(1,5):
            if i>=j:
                col=sea if i*j<=8 or i==j==3 else rust if i*j<16 or i==j==4 else rule
                dot(X(i),Y(j),5 if col!=rule else 1.5,col)
    for j in range(1,5):text(39,Y(j)-3,j,gray,9)
    for m,n in [(1,15),(4,4)]:
        c.setStrokeColor(color(ink));c.setLineWidth(1.1);c.circle(X(n),Y(m),8,stroke=1,fill=0)
    line(X(4)+10,Y(4),X(15),Y(4),ink,1,[3,3]);line(X(15),Y(4),X(15),Y(1)+9,ink,1,[3,3])
    text(290,118,'one product at two splits',ink,10,True)
    text(13,109,'m',ink,11,True);text(444,17,'n',ink,11,True)
    done()
split();circles();widths();bands();lattice()
