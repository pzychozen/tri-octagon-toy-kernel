"""Original vector diagrams for the addendum. Run in the source directory."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as col
from math import sin,cos,tau,sqrt
navy='#132D41'
sea='#006B66'
rust='#9C441F'
gray='#415C6E'
rule='#B7CCCE'
def label(x,y,s,f=10,ink=navy,bold=False):
    c.setFillColor(col(ink));c.setFont('Helvetica-Bold' if bold else 'Helvetica',f)
    c.drawCentredString(x,y,s)
def line(p,q,ink=navy,lw=1):
    c.setLineWidth(lw);c.setStrokeColor(col(ink));c.line(*p,*q)
def dot(p,ink=sea,r=3):
    c.setLineWidth(.65);c.setStrokeColor(col('#FFFFFF'));c.setFillColor(col(ink))
    c.circle(*p,r,fill=1,stroke=1)
def xy(x,y,r,t):return (x+r*cos(tau*t),y+r*sin(tau*t))
c=Canvas('distance.pdf',pagesize=(458,133),invariant=1)
c.setTitle('One ruler and three unoriented lines')
label(111,119,'POSITION ON A LINE',9,sea,True)
line((224,6),(224,126),rule,.6)
line((19,65),(202,65))
for x,s in zip((24,111,198),('-1/12','0','+1/12')):
    dot((x,65),rust if x==111 else sea,4)
    label(x,47,s,11,navy,True)
for x in (67.5,154.5):label(x,76,'1/12',10,gray)
for x in (24,198):line((x,32),(x,24),rust)
line((24,28),(198,28),rust)
label(111,10,'Outer span   1/6',10,rust,True)
label(343,119,'DIRECTIONS OF THREE LINES',9,sea,True)
p,q,v=(299,25),(383,25),(341,25+42*sqrt(3))
for a,b,ink in [(p,q,sea),(q,v,rust),(v,p,navy)]:
    line(a,b,ink,2)
    for t in (0,1):
        u,w=(a,b) if t else (b,a)
        line(u,(u[0]+.15*(u[0]-w[0]),u[1]+.15*(u[1]-w[1])),ink,.65)
label(341,47,'60°',11,navy,True)
label(290,70,'60°',11,navy,True)
label(392,70,'120°',11,rust,True)
label(341,9,'0°',10,sea,True)
c.save()
c=Canvas('marks.pdf',pagesize=(458,126),invariant=1)
c.setTitle('Labelled marks and one output')
for x,ink in [(54,sea),(96,rust)]:
    c.setLineWidth(1.3);c.setStrokeColor(col(ink));c.circle(x,70,42)
    for j in range(12):dot(xy(x,70,42,j/12),ink,3.3)
    label(x+(-19 if ink==sea else 19),66,'12',12,ink,True)
for j in [-1,1]:
    dot(xy(54,70,42,j/6),navy,4.1)
label(75,8,'24 labels at 22 locations',9.5,gray)
label(164,65,'+',16,gray,True)
for j in range(8):line(xy(232,70,43,(j+.5)/8),xy(232,70,43,(j+1.5)/8),sea,1.3)
for j in range(8):dot(xy(232,70,43,(j+.5)/8),sea,3.4)
label(232,66,'8',12,sea,True)
label(232,8,'8 labels',9.5,gray)
line((294,70),(333,70),gray)
for j in [-1,1]:line((327,70+j*4),(333,70),gray)
c.setFillColor(col('#EBF5F3'));c.roundRect(350,41,99,58,4,stroke=0,fill=1)
label(399.5,74,'1',15,navy,True)
label(399.5,57,'record',11,navy)
label(399.5,8,'Observation',9.5,gray)
c.save()
