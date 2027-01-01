"""True-scale semicircles and signed marks in the 9,33,121 example."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont('Sans','C:/Windows/Fonts/arial.ttf'))
pdfmetrics.registerFont(TTFont('Bold','C:/Windows/Fonts/arialbd.ttf'))
c=Canvas('radii.pdf',pagesize=(530,225),invariant=1)
c.setTitle('Three ordered starts and two radii at step eight')
sea,rust,ink,grey='#006B66','#9C441F','#132D41','#476478'
def line(x,y,a,b,col,w):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.line(x,y,a,b)
def lab(x,y,t,col=ink,sz=11,bold=False):
    c.setFillColor(HexColor(col));c.setFont('Bold' if bold else 'Sans',sz);c.drawCentredString(x,y,t)
def dot(x,y,col):
    c.setFillColor(HexColor(col));c.circle(x,y,3.7,fill=1,stroke=0)
x=212;y=35;z=2.70
c.setFillColor(HexColor('#F0F6F6'));c.roundRect(0,0,530,225,9,fill=1,stroke=0)
line(21,y,405,y,grey,1)
line(x,y,x,y+65*z+4,'#B3C6CE',.8)
for r,col in [(65,sea),(33,rust)]:
    c.setLineWidth(2.1);c.setStrokeColor(HexColor(col));c.arc(x-r*z,y-r*z,x+r*z,y+r*z,0,180)
c.setDash(4,3)
line(20,y+33*z,404,y+33*z,grey,1)
c.setDash()
for h in [-56,0,56]:
    X=x+h*z
    line(X,y,X,y+33*z,'#91A8B1',.8)
    dot(X,y+33*z,rust if h==0 else sea)
    lab(X,17,str(h).replace('-','−') if h<=0 else '+56',grey)
lab(x,137,'(33, 33)',rust,12,True)
lab(x-56*z+32,107,'(9, 121)',sea,11,True)
lab(x+56*z-32,107,'(121, 9)',sea,11,True)
for a in [33,65]:line(x+a*z,y-4,x+a*z,y+4,ink,1.2)
line(x+33*z,y+14,x+65*z,y+14,ink,1)
for a in [33,65]:line(x+a*z,y+10,x+a*z,y+18,ink,1)
lab(x+49*z,y+20,'32',ink,12,True)
lab(463,164,'OUTER RADIUS',sea,9,True);lab(463,138,'65',sea,22,True)
lab(463,100,'INNER RADIUS',rust,9,True);lab(463,74,'33',rust,22,True)
lab(463,36,'HEIGHT   33',ink,11,True)
c.save()
