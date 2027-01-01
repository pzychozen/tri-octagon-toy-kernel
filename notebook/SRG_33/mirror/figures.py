"""Draw from the certified centers and exact observation rule. Requires Windows Arial."""
from pathlib import Path
import os, math, json
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
d=Path(__file__).resolve().parent
for n,t in [('A','arial.ttf'),('B','arialbd.ttf')]:
    pdfmetrics.registerFont(TTFont(n,str(Path(os.environ['WINDIR'])/'Fonts'/t)))
ink='#132D41';sea='#006B66';rust='#9C441F';gray='#415C6E';teal='#DFF1ED';warm='#F9EBDF';rule='#B7CCCE'
def start(n,h):
    c=Canvas(str(d/(n+'.pdf')),pagesize=(480,h),invariant=1,pageCompression=1)
    c.setTitle('SRG III-B / '+n)
    c.setAuthor('Hilmir Frímann Halldórsson · AI-assisted figure')
    return c
def line(x,y,z,w,col=rule,lw=.8):
    c.setLineWidth(lw);c.setStrokeColor(HexColor(col));c.line(x,y,z,w)
def label(x,y,s,col=ink,sz=10,b=False,mode='c'):
    c.setFont('B' if b else 'A',sz);c.setFillColor(HexColor(col))
    {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[mode](x,y,str(s))
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,stroke=0,fill=1)
def dot(x,y,col,r=3.6):
    c.setFillColor(HexColor(col));c.circle(x,y,r,stroke=0,fill=1)
def done():
    c.showPage();c.save()

data=json.loads((d/'contour/results.json').read_text())
c=start('ordinates',135)
label(68,121,'Height   Im(s)',gray,10,True,'l')
label(464,121,'Re(s) = ½',sea,10,True,'r')
for r,(tag,n) in enumerate([('zeta','ζ(s)'),('Delta','Δ series')]):
    y=90-44*r
    label(57,y-3,n,ink,11,True,'r')
    rect(68,y-15,396,30,teal)
    line(68,y,464,y,sea,.6)
    for a in data[tag]['center_y']:
        dot(68+float(a)*396/32,y,sea)
for t in range(0,33,4):
    x=68+396*t/32
    label(x,9,t,gray)
    line(x,24,x,29,gray)
    if t==16:
        c.setDash(3,2);line(x,30,x,108,rust,1);c.setDash()
        label(x,111,'16',rust,9,True)
done()
c=start('controls',142)
def axis(q):return 131+335*q/12
for q in range(0,13,2):
    label(axis(q),7,str(q),gray)
    line(axis(q),22,axis(q),128,sea if q==6 else rule,1.4 if q==6 else .5)
for j,(name,title) in enumerate([('E8_cubed','E₈  ×  E₈  ×  E₈'),('Leech','Leech'),('mix_9_59','9 to 59 mixture')]):
    row=data['controls'][name]
    x,z=[axis(float(t)) for t in row['u_real_centers']]
    y=111-39*j
    label(2,y,title.replace('₈','8'),ink,11,True,'l')
    label(2,y-13,'height '+('%.6f'%float(row['height'])),gray,9,False,'l')
    line(x,y,z,y,rust,1.2)
    dot(x,y,rust,3);dot(z,y,rust,3)
    for pos,txt,dx,mode in [(x,row['u_real_centers'][0],-3,'r'),(z,row['u_real_centers'][1],3,'l')]:
        label(pos+dx if j==2 else pos,y+6,'%.4f'%float(txt),rust,9,True,mode if j==2 else 'c')
label(axis(6),132,'Mirror at u = 6',sea,10,True)
done()
c=start('observer',137)
for i,(name,j,m) in enumerate([('Original',0,0),('One cell left',1,0),('Observer follows',1,-1)]):
    x0=8+i*161
    col=sea if i!=1 else rust
    label(x0+68,122,name,col,11,True)
    for t in range(-4,5):
        x=x0+(t+4)*16
        a=1.5*math.cos((t+j)*math.pi/3)
        rect(x,77+min(0,18*a),11,abs(18*a),col if t==m else '#9DBCBF')
        if t==m:
            c.setStrokeColor(HexColor(col));c.setLineWidth(.9)
            c.rect(x-2,46,15,62,stroke=1,fill=0)
    line(x0-4,77,x0+142,77,gray)
    label(x0+69,26,'m = '+str(m).replace('-','−')+'     a = '+('%.2f'%(1.5*math.cos((m+j)*math.pi/3))),col,10,True)
    label(x0+69,8,('0.152879   /   0.847121' if i!=1 else '0.500000   /   0.500000'),ink,10)
done()
