"""Typeset the short standalone mathematics note, including editable vector figures."""
import os,math
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
from matplotlib.textpath import TextPath
from matplotlib.path import Path as Mp
matplotlib.rcParams['mathtext.fontset']='stix'
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.utils import simpleSplit
from pypdf import PdfReader
P=Path(__file__).resolve().parent
out=P/'output/pdf/When_the_observer_changes_sides.pdf'
out.parent.mkdir(exist_ok=True,parents=True)
for f,file in [('sans','segoeui'),('bold','segoeuib'),('serif','georgia'),('mono','consola')]:
    fm.registerFont(TTFont(f,str(Path(os.environ.get('WINDIR','C:/Windows'))/'Fonts'/(file+'.ttf'))))
W,H=A4
c=canvas.Canvas(str(out),pagesize=(W,H),invariant=1)
c.setTitle('When the observer changes sides')
c.setAuthor('Tri-Octagon / SRG research')
ink='#142E3C';dark='#0D2838';teal='#006B63';mut='#4A6270';mist='#E8F2F0';gray='#CADADD'
orange='#A44820';mint='#66DDD0';gold='#F9C365';white='#FFFFFF'
X=43;R=W-X;D=R-X
def text(x,y,s,font='sans',size=11,col=ink,align='l'):
    c.setFillColor(HexColor(col));c.setFont(font,size)
    width=fm.stringWidth(s,font,size)
    q=x-(width if align=='r' else width/2 if align=='c' else 0)
    assert 15<q and q+width<W-15,(s,width,x)
    c.drawString(q,H-y,s)
def line(x,y,X,Y,col=gray,lw=.8):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw);c.line(x,H-y,X,H-Y)
def box(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,H-y-h,w,h,stroke=0,fill=1)
def disk(x,y,r,col,fill=1,lw=.8):
    c.setLineWidth(lw);c.setFillColor(HexColor(col));c.setStrokeColor(HexColor(col))
    c.circle(x,H-y,r,fill=fill,stroke=1-fill)
def para(y,s,size=11.3,lead=16.2,x=X,width=D,col=ink):
    words=simpleSplit(s,'sans',size,width)
    for a in words:text(x,y,a,'sans',size,col);y+=lead
    return y
def eq(y,s,size=16,x=W/2,col=teal,width=D):
    path=TextPath((0,0),'$'+s+'$',size=size,usetex=False)
    bounds=path.get_extents()
    scale=min(1,width/bounds.width)
    c.saveState();c.translate(x,H-y);c.scale(scale,scale)
    c.translate(-(bounds.x0+bounds.x1)/2,-(bounds.y0+bounds.y1)/2)
    p=c.beginPath()
    for v,op in path.iter_segments(curves=True,simplify=False):
        if op==Mp.MOVETO:p.moveTo(*v)
        elif op==Mp.LINETO:p.lineTo(*v)
        elif op==Mp.CURVE3:
            ax,ay,bx,by=v
            p.curveTo((last[0]+2*ax)/3,(last[1]+2*ay)/3,(bx+2*ax)/3,(by+2*ay)/3,bx,by)
        elif op==Mp.CURVE4:p.curveTo(*v)
        elif op==Mp.CLOSEPOLY:p.close()
        last=v[-2:]
    c.setFillColor(HexColor(col));c.drawPath(p,stroke=0,fill=1,fillMode=1);c.restoreState()
def top(i,label,title):
    text(X,38,'TRI-OCTAGON    /    SRG     +     PAPER G','mono',10,teal)
    text(R,38,label.upper(),'mono',10,mut,'r')
    line(X,50,R,50)
    text(X,91,title,'serif',27.7)
    line(X,797,R,797)
    text(X,816,'INDEPENDENT REVIEW     /     01 JAN 2027     /     GEOMETRY EDITION','mono',8.8,mut)
    text(R,816,str(i)+'   /   5','mono',9.5,teal,'r')
def head(y,s):text(X,y,s,'bold',14,ink)
def table(y,columns,vals,widths,aligns,h=28):
    for n,row in enumerate([columns]+vals):
        box(X,y,D,h,dark if n==0 else mist if n%2 else '#F5F8F8')
        x=X
        for j,(k,w) in enumerate(zip(row,widths)):
            a=aligns[j]
            width=fm.stringWidth(k,'bold' if n==0 or j==0 else 'sans',10.7)
            assert width<w-8,(k,width,w)
            text(x+(10 if a=='l' else w-10 if a=='r' else w/2),y+h*.5+3.6,k,
                 'bold' if n==0 or j==0 else 'sans',10.7,white if n==0 else ink,a)
            x+=w
        y+=h
    return y
def finish(y):
    print('Last baseline',round(y,1));assert y<790
    c.showPage()
top(1,'01   /   Result','When the observer changes sides')
y=para(123,'A labelled triangle can return to the same shape while a continuously followed point moves to its partner. Two orbits of the unchanged Paper G equations do this under both paths tested. Both are unstable and unreachable from the usual vesica starts.',12.3,17.5)
y+=5
box(X,y,D,163,dark)
for j,angle in enumerate([0,-math.pi/2,-math.pi,-math.pi*3/2,-math.pi*2]):
    x=X+55+j*(D-110)/4;cy=y+71
    for r in [36,23]:disk(x,cy,r,'#507286',0)
    for r,t,color in [(36,angle,mint),(23,angle/2,gold),(23,angle/2+math.pi,'#EB8668')]:
        xx=x+r*math.cos(t);yy=cy-r*math.sin(t)
        line(x,cy,xx,yy,color,1.15);disk(xx,yy,4,color)
    disk(x,cy,2,white)
    text(x,y+128,['Start','1/4 turn','1/2 turn','3/4 turn','Return'][j],'mono',9.2,white,'c')
text(X+15,y+151,'SHAPE PHASE','mono',9.2,mint)
text(X+134,y+151,'FOLLOWED ORIGIN','mono',9.2,gold)
text(R-15,y+151,'PARTNER','mono',9.2,'#FFB69A','r')
y=para(y+180,'Schematic of one clockwise shape turn. The inner points rotate half as far. The five frames show equal angular progress, independent of update time.',10,13.4,col=mut)
head(y+17,'Three returns and one important disagreement')
y=para(y+38,'Each numerical example returns after the listed number of updates up to the same rotation of all three labelled channels. The equations give discrete states. We compared two ways of filling in the motion between them and a third rule that only matches tick endpoints.')
y=table(y+1,['Orbit','Ticks','Rotation','Straight path','Both stages','Nearest pair'],[
['3A','3','+179.966°','Swap','Swap','Return'],
['3B','3','+121.995°','Return','Swap','Return'],
['4','4','-0.123°','Swap','Swap','Return'],
['Selected','2','0°','Return','Return','Return']],[86,53,87,100,91,D-417],'lccccc',25)
y=para(y+17,'Straight paths and nearest pairs use the common host frame. The stage path follows each actual prestage and simultaneous kick. Orbit 3B shows why an observer rule must specify what happens between readings.',10,13.4,col=mut)
head(y+18,'What the ordinary launch does')
y=para(y+39,'The original Fourier start and the intensity-matched midpoint approach the selected two-cycle on opposite parities. Lean proves that both continuous paths return each observer on this cycle. The three other orbits are independently certified by two interval calculations.')
finish(y)
top(2,'02   /   Transport','How to tell whether the labels swap')
y=para(122,'Let z be the three complex channel values and g their centroid. Viewing them from p gives displacements y = z − p. Divide the sum of squared cyclic determinants by three times the squared intensity. The Gram identity gives')
eq(y+19,r'M(y)=\frac{1}{12}\left(1-\frac{|\sum_j y_j^2|^2}{(\sum_j |y_j|^2)^2}\right),\qquad \delta=g^2-\frac{1}{3}\sum_j z_j^2.',17)
y=para(y+56,'For a noncollapsed triangle the maximizing origins are exactly g ± √δ. They coincide in the equilateral case. A zero of δ is a merger, so the exchange test requires an entire path without zeros.')
head(y+17,'A rotation-independent test')
y=para(y+38,'Put ω = exp(2πi/3). The nonconstant Fourier coefficients of the labelled triple factor the discriminant. A common rotation multiplies both coefficients by the same phase.')
eq(y+18,r'a=\frac{z_0+\omega z_1+\omega^2z_2}{3},\quad b=\frac{z_0+\omega^2 z_1+\omega z_2}{3},\quad \delta=-2ab.',16)
eq(y+63,r'\left(\frac{p-g}{b}\right)^2=-2\,\frac{a}{b}.',20)
y=para(y+99,'On a relative return, a/b closes exactly. One turn of that ratio turns the normalized origin halfway around. An odd winding exchanges the origins. An even winding returns each to itself. Continuity fixes the sign because a continuous ratio taking values only +1 and −1 cannot change between them.')
y=table(y+3,['Orbit','Shape, chord','Shape, staged','δ, chord','δ, staged'],[
['3A','-1','-1','1','3'],['3B','0','-3','0','3'],['4','-1','-1','1','5']],[76,116,116,98,D-406],'lcccc',24)
y=para(y+17,'Each column counts turns. The δ columns use the host frame. Changing continuous frames can change the count by an even number. The exchange parity is unchanged for the same path.',10,13.4,col=mut)
head(y+18,'How the numerical orbits were checked')
y=para(y+39,'One verifier solves for six initial coordinates and a rotation angle with one phase fixed. A second eliminates the angle and solves five real equations. Each verifies a contraction on an interval box and excludes shorter relative returns. One follows the two Fourier phases, the other counts oriented crossings of a fixed ray. Both exclude mergers and agree on all four winding counts.')
finish(y)
top(3,'03   /   Exchange','A right angle hidden between ticks')
y=para(122,'The observer can turn through a right angle even when none of the saved states shows it. The argument needs only continuity, distinct origins and an exchange. It does not prescribe an angle, a speed or a hinge.',12,17)
eq(y+21,r'd(t)=\frac{p(t)-g(t)}{b(t)},\qquad u(t)=\frac{d(t)}{d(0)},\qquad u(t)^2=\frac{a(t)/b(t)}{a(0)/b(0)}.',16)
y=para(y+61,'As the labels exchange, u goes from +1 to −1 without passing through zero. Its real part must vanish at an interior point. There u = is for some nonzero real s. Thus the direction is perpendicular to the start and the relative shape is exactly −s². This proof also allows a path that reverses direction.')
y+=6
box(X,y,D,139,dark)
cx=X+83;cy=y+69
pts=[(cx+49,cy),(cx,cy+49),(cx-49,cy),(cx,cy-49)]
for j in range(4):
    line(*pts[j],*pts[(j+1)%4],gold,1.4)
for j in [0,1]:line(*pts[j],*pts[j+2],'#7DA7AD',.9)
for j in [0,2]:disk(*pts[j],5,mint,0,1.8)
for j in [1,3]:disk(*pts[j],5,gold)
line(cx,cy-10,cx+10,cy-10,mint);line(cx+10,cy-10,cx+10,cy,mint)
text(X+164,y+31,'A square made from two moments','bold',13,white)
para(y+54,'Put both pairs on the unit circle. The initial directions are ±1. The crossing directions are ±i. These four points form a square with side √2 and diagonal 2. The square records directions at two times. The actual distances from the centroid may differ.',10.8,14.6,X+164,D-177,mint)
y+=167
head(y,'Where the crossings occur')
y=para(y+21,'All 13 committed readings, counting the returns, and all 10 prestages have Re(u²) > 0.3837. Yet the reconstructed paths cross the negative real axis seven times in total. The table reports the local fraction of the indicated segment, measured from zero at its start.')
y=table(y+4,['Orbit','Reconstruction','Tick from zero','Piece','Local fraction'],[
['3A','Straight','2','Chord','0.63499510'],
['3A','Staged','2','Kick','0.68445092'],
['3B','Staged','0','Amplitude','0.48394052'],
['3B','Staged','1','Amplitude','0.47943219'],
['3B','Staged','2','Amplitude','0.48188274'],
['4','Straight','1','Chord','0.69692511'],
['4','Staged','1','Kick','0.75675560']],[67,116,110,95,D-388],'lcccc',22.2)
y=para(y+19,'The straight path of 3B has no crossings. Each displayed value is the midpoint of an interval of width 2⁻²⁶, rounded to eight places. Interval tests certify one simple crossing per bracket and exclude all others. In the offline lab, choose tab 05, then 3B and Find 90°.',10.4,14.5,col=mut)
finish(y)
top(4,'04   /   Geometry','Can the diamond select a right angle?')
y=para(122,'Reflect the second triangle across the common base and keep the well labels fixed. For a single planar observer, the base midpoint uniquely maximizes the smaller face score. Each face scores 2/25, exactly 24/25 of its individual ceiling. A spatial observer with two separate projected origins can reach both ceilings instead.')
head(y+17,'Four origins arise before a fold')
y=para(y+38,'The first unequal update splits the centroid optimum on each face. In the original unit-side drawing, both upper points are strictly above the base and their reflected partners are below. The four locations are distinct. The base vertices subsequently evolve independently on each face.')
y+=2
box(X,y,D,155,mist)
for i,(phi,title) in enumerate([(0,'Flat'),(math.pi/4,'45° fold'),(math.pi/2,'90° fold')]):
    x=X+D*(i+.5)/3; cy=y+67;r=42
    A=(x+r,cy);B=(x-r*math.cos(phi),cy-r*math.sin(phi))
    points=[A,B,(2*x-A[0],cy),(2*x-B[0],2*cy-B[1])]
    line(x-54,cy,x+54,cy,'#A6C7C3',.6);line(x,cy-52,x,cy+52,'#A6C7C3',.6)
    for t in range(4):line(*points[t],*points[(t+1)%4],ink,1.1)
    for t in [0,2]:disk(*points[t],5,teal)
    for t in [1,3]:disk(*points[t],7,orange,0,1.7)
    text(x,y+137,title,'bold',10.4,ink,'c')
y=para(y+172,'View along the hinge at halfway through the constructed exchange path. The flat pairs overlap. With a right fold the two diameters span a square of side √2 and diagonal 2.',10,13.4,col=mut)
head(y+16,'Deriving the angle from an observation')
y=para(y+37,'Let w = x + iy have unit magnitude. Rotate the second plane by φ about the x-axis. The origins are the two antipodal pairs generated by the following vectors.')
eq(y+13,r'A=(x,y,0),\qquad B=(x,-y\cos\phi,y\sin\phi).',15)
y=para(y+42,'Project the four points along the hinge. Their enclosed area is twice the absolute determinant of the projected vectors. For every y ≠ 0 the unique maximum between 0° and 180° occurs at 90°.')
eq(y+14,r'\mathcal{A}_{\rm end}=2y^2|\sin\phi|.',17)
y=para(y+43,'The objective matters. Averaging the squared area in the rectangle’s own plane over four successive 45° directions gives 8/3 − (3/2)(cos φ − 1/3)². This selects about 70.53°. Neither criterion chooses the inward handedness. Paper G has no fold-angle variable.')
finish(y)
top(5,'05   /   Limits','Which launches can reach the orbits?')
y=para(122,'Fix the original Paper G parameters. The phase kicks preserve the prestage moduli. With the given three wells, write the prestage and the maximum channel amplitude as')
eq(y+16,r'v_j=\frac{12+k_j-|z_j|^2}{20}\,z_j+\frac{z_{j-1}+z_{j+1}}{5},\qquad B(z)=\max_j |z_j|.',16)
head(y+58,'A sharp invariant region')
y=para(y+79,'Lean establishes the exact range of positive R for which every state with B(z) ≤ R stays within that bound under the full update. With k = 6.35310346037241, the largest well, set')
eq(y+15,r'a=\sqrt{(12+k)/3},\qquad a^3/6\ \leq R\leq 5,\qquad a^3/6\approx 2.521919.',15.8)
y=para(y+48,'For the upper estimate each neighbour contributes at most R/5. The positive radial term is bounded by the cubic maximum at a. For a negative coefficient, R ≤ 5 and the smallest well equal to 1 bound its magnitude by 3R/5. For R > 5 the input (R, −R, −R) violates the cap at the first well. Aligned neighbours at the largest well give the sharp lower cutoff.')
y+=5
box(X,y,D,86,dark)
text(X+14,y+24,'All three relative orbits lie outside that region.','bold',12.4,white)
para(y+45,'At every tick their largest channel exceeds 5.587. The matched vesica preparations have intensity 3 and remain below the cap 3. The examples cannot attract them, even after phase alignment.',10.7,14.5,X+14,D-28,mint)
y+=112
head(y,'Timing and the limits of the evidence')
y=para(y+22,'For the upper and lower centroid launches, first visits to the same open window occur at 197 and 196. At the midpoint the order is 198 and 199. Of 1,026 signed preparations on two intensity grids the upper face led 504 times and the lower led 522. A separate rational start gives 0 and 3. Thus mirror symmetry alone cannot force adjacency.')
y=para(y+7,'The three relative cycles have co-rotating derivative traces above 131 in six real dimensions, implying instability. The remaining question is whether a different exchanging return exists inside the bounded region. The present evidence neither proves nor rules out such an orbit.')
y+=9;line(X,y,R,y)
text(X,y+19,'SOURCES AND REPLAY','mono',10,teal)
para(y+38,'Geometry by Hilmir Frímann Halldórsson. Paper G v0.1.1, revision 83a7c0f. Mathematical kernel ee879ec. See the companion proof map, interval checks and offline laboratory, tab 05.',10,14,col=mut)
c.linkURL('https://github.com/pzychozen/trioctagon-physics/blob/83a7c0f5e21e1314a7fcf542dafebd2556433ff7/papers/PAPER_G/v0.1.1/source/paper_g.tex',(X,H-y-58,R,H-y-25),relative=0)
finish(y+57)
c.save()
pdf=PdfReader(out)
assert len(pdf.pages)==5 and 'When the observer' in pdf.pages[0].extract_text()
print(out.name,out.stat().st_size)
