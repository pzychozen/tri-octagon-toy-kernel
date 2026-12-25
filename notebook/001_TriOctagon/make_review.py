"""Typeset the review with vector diagrams. Run after verify.py on Windows."""
import json, math, re, html
from pathlib import Path
from itertools import combinations
import numpy as np
from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
import reportlab

base=Path(__file__).resolve().parent
data=json.loads((base/"results.json").read_text(encoding="utf8"))
src=(base/"REVIEW.md").read_text(encoding="utf8")
pages=src.split("\n## ")[1:]
target=base/"output/pdf/001_TriOctagon_review.pdf"
target.parent.mkdir(exist_ok=True,parents=True)
for tag,font in dict(Text="cambria.ttc",Bold="cambriab.ttf",Head="georgia.ttf",
                     UI="segoeui.ttf",Strong="seguisb.ttf").items():
    fm.registerFont(TTFont(tag,"C:/Windows/Fonts/"+font))
fm.registerFontFamily("Text",normal="Text",bold="Bold")
W,H=A4
L=46
R=W-L
width=R-L
ink="#142E41"
body="#203747"
muted="#46616F"
line="#CDDCDE"
accent="#006C68"
sand="#F1F6F4"
cols=["#007B73","#BF5129","#5355AB"]
c=canvas.Canvas(str(target),pagesize=A4, pageCompression=1,invariant=1)
c.setTitle("Tri-Octagon | Paper 001 | Geometry and symmetry closure")
c.setAuthor("Codex | NGI research notebook")
c.setSubject("Independent reading of the paper dated 29 October 2025")
def stroke(color,w=1):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
def fill(color):
    c.setFillColor(HexColor(color))
def seg(x1,y1,x2,y2,col=line,w=.7):
    stroke(col,w)
    c.line(x1,y1,x2,y2)
def label(x,y,s,size=10,col=ink,font="UI",align="left"):
    assert not any(ord(a) not in fm.getFont(font).face.charToGlyph for a in s),s
    c.setFont(font,size)
    fill(col)
    {"left":c.drawString,"right":c.drawRightString,"center":c.drawCentredString}[align](x,y,s)
def dot(x,y,r,color):
    fill(color)
    c.circle(x,y,r,fill=1,stroke=0)
def tri(x,y,r,color):
    fill(color)
    sh=c.beginPath()
    sh.moveTo(x,y+r*1.15)
    sh.lineTo(x-r,y-r*.8)
    sh.lineTo(x+r,y-r*.8)
    sh.close()
    c.drawPath(sh,fill=1,stroke=0)
def mark(k,x,y,r=3):
    fill(cols[k])
    if k==0: dot(x,y,r,cols[0])
    if k==1: c.rect(x-r*.95,y-r*.95,1.9*r,1.9*r,fill=1,stroke=0)
    if k==2: tri(x,y,r*1.12,cols[2])
def ring(x,y,r,col=line):
    stroke(col,.65)
    c.circle(x,y,r,fill=0,stroke=1)
def draw_first(y):
    cy=y-78
    X=L+120
    label(X,y-11,"ALONG  u",9,accent,"Strong","center")
    label(L+375,y-11,"FROM THE SIDE",9,accent,"Strong","center")
    seg(L+247,y-3,L+247,y-146)
    pos=[(X+47*math.cos(a),cy+47*math.sin(a)) for a in np.deg2rad([30,150,270])]
    for a,b in combinations(pos,2):
        seg(*a,*b,"#A6BDC2",.9)
    for k,(px,py) in enumerate(pos):
        seg(X,cy,px,py,cols[k],1.35)
        mark(k,px,py,3.5)
        label(px+(px-X)*.32,py+(py-cy)*.26-3,"ABC"[k],10,cols[k],"Strong","center")
    dot(X,cy,2.5,ink)
    label(X+6,cy-10,"0",10,ink)
    X=L+375
    seg(X,cy-48,X,cy+53,muted,1)
    tri(X,cy+53,2.5,muted)
    label(X+7,cy+48,"u",11,muted,"Text")
    top=cy+15
    seg(X-86,top,X+86,top,"#A6BDC2")
    for k,dx in enumerate([68,-68,0]):
        seg(X,cy-40,X+dx,top,cols[k],1.35)
        mark(k,X+dx,top,3.5)
        label(X+dx+(10 if k==2 else 0),top+8,"ABC"[k],10,cols[k],"Strong","center")
    dot(X,cy-40,2.8,ink)
    label(X+8,cy-44,"origin",8.8,muted)
    label(X+79,top-15,"1/√3",10,muted,"Text","center")
    label(L+120,y-160,"Three transverse parts sum to zero.",9.4,muted,"UI","center")
    label(X,y-160,"All three have the same axial component.",9.4,muted,"UI","center")
def draw_second(y):
    d=data["control_projections"]
    X=L+97
    cy=y-83
    for v,_ in d["control_rings"]:
        ring(X,cy,65*v,"#B3C9CE")
    for i,(name,(a,b)) in enumerate(d["coordinates"].items()):
        mark(i//8,X+a*65,cy+b*65,2.7)
    X=L+211
    label(X,y-17,"CONTROL  /  ANGULAR GAPS",9.5,accent,"Strong")
    label(X,y-35,"Four gaps repeat twice per octet, up to cyclic order.",9.2,muted)
    for k,gaps in enumerate(d["angle_steps_deg"]):
        yy=y-57-22*k
        seg(X,yy-6,R-3,yy-6)
        mark(k,X+4,yy+3)
        label(X+17,yy,"ABC"[k],10,cols[k],"Strong")
        for j,g in enumerate(gaps[:4]):
            label(X+72+60*j,yy,f"{g:.0f}°",10,ink,"UI","right")
    label(X,y-128,"A regular octagon would give eight gaps of 45°.",9.4,ink,"Strong")
    label(X,y-145,"Only the 24 selected roots are marked on the rings.",9.3,muted)
def draw_third(y):
    V=np.array(data["reviewer_construction"]["tetrahedron_coordinates"],float)
    v=np.array([.36,.55,.78])
    v/=np.linalg.norm(v)
    a=np.cross([0,0,1],v)
    a/=np.linalg.norm(a)
    b=np.cross(v,a)
    # Rotate the view in its own plane so the first apex is easy to locate.
    Q=np.array([a,b]).T
    for n in range(2):
        X=L+108+n*190
        Y=y-69
        P=(1-2*n)*V
        coords=P@Q*33+np.array([X,Y])
        for i,j in combinations(range(4),2):
            k=int(np.argmax(np.abs(P[i]+P[j])))
            c.saveState()
            if (P[i]+P[j])@v<0: c.setDash(2.8,2.3)
            seg(*coords[i],*coords[j],cols[k],1.3)
            c.restoreState()
        for i,j in combinations(range(4),2):
            k=int(np.argmax(np.abs(P[i]+P[j])))
            mark(k,*((coords[i]+coords[j])/2),3.35)
        for i,p in enumerate(coords):
            dot(*p,3 if i else 4,ink)
        label(X,y-142,["Centered tetrahedron","Inverted tetrahedron"][n],9.3,muted,"Strong","center")
    for k,s in enumerate(["A    12  /  34","B    13  /  24","C    14  /  23"]):
        mark(k,L+404,y-44-24*k)
        label(L+418,y-47-24*k,s,10.4,cols[k],"Strong")
    label(L+397,y-117,"Same midpoints",9.3,muted,"UI")
def render_line(s):
    s=html.escape(s,quote=False)
    s=re.sub(r"\*\*(.+?)\*\*",r"<b>\1</b>",s)
    s=re.sub(r"\[([^\]]+)\]\((https://[^)]+)\)",r'<link href="\2" color="#006C68"><u>\1</u></link>',s)
    s=s.replace("δ_CP","δ<sub>CP</sub>").replace("σ_z","σ<sub>z</sub>").replace("Uμ₃","U<sub>μ3</sub>").replace("Uμ₂","U<sub>μ2</sub>")
    return s
def table(rows,y,draw):
    rr=[[x.strip() for x in row.strip("|").split("|")] for row in rows if "---" not in row]
    n=len(rr[0])
    for i,row in enumerate(rr):
        if draw:
            if i==0:
                fill(sand)
                c.rect(L,y-20,width,20,fill=1,stroke=0)
            for j,s in enumerate(row):
                label(L+width*j/n+10,y-13.7,s,9.7,accent if i==0 else ink,"Strong" if i==0 else "UI")
            seg(L,y-20,R,y-20)
        y-=20
    return y-10
def layout(i,chunk,size,draw=False):
    title,rest=chunk.strip().split("\n",1)
    title=title.split("| ")[1]
    y=H-43
    if draw:
        c.bookmarkPage("page"+str(i))
        c.addOutlineEntry(title,"page"+str(i))
        label(L,y,"NGI     /     PAPER  001",9.4,accent,"Strong")
        label(R,y,"INDEPENDENT REVIEW     /     24 DEC 2026",8.7,muted,"Strong","right")
        seg(L,y-11,R,y-11,accent,1.1)
        label(L,y-46,title,24.7,ink,"Head")
        seg(L,45,R,45)
        label(L,28,"TRI-OCTAGON     /     RESEARCH NOTEBOOK",8.3,muted,"Strong")
        label(R,28,f"{i:02d}     /     08",9,accent,"Strong","right")
    y-=63
    if i==1:
        if draw:
            label(L,y-9,"Tri-Octagon Geometry and SU(3) × SU(2) Symmetry Closure",12,accent,"Strong")
            label(L,y-25,"Hilmir F. Halldórsson and GPT-5   /   29 October 2025   /   41 pages",9.6,muted)
        y-=42
    for block in rest.strip().split("\n\n"):
        if block.startswith("### "):
            if draw: label(L,y-14,block[4:],14,ink,"Strong")
            y-=22
        elif block.startswith("|"):
            y=table(block.splitlines(),y-2,draw)
        elif block.startswith("[Figure"):
            if draw: {1:draw_first,2:draw_second,4:draw_third}[i](y)
            y-={1:176,2:175,4:156}[i]
        elif block.startswith("> "):
            eqs=[line[2:] for line in block.splitlines()]
            height=20*len(eqs)+14
            if draw:
                fill(sand)
                c.rect(L,y-height,width,height,fill=1,stroke=0)
                seg(L,y,L,y-height,accent,1.9)
                for j,eq in enumerate(eqs):
                    if "M_" in eq:
                        p=Paragraph(re.sub(r"M_([NΛΣΞ])",r"M<sub>\1</sub>",eq),
                                    ParagraphStyle("mass",fontName="Text",fontSize=13,
                                                   alignment=1,leading=19,textColor=HexColor(ink)))
                        p.wrap(width,22)
                        p.drawOn(c,L,y-27-20*j)
                    else:
                        assert fm.stringWidth(eq,"Text",12.5)<width-24
                        label(W/2,y-21-20*j,eq,12.5,ink,"Text","center")
            y-=height+11
        else:
            sty=ParagraphStyle("txt",fontName="Text",fontSize=size,leading=size*1.313,
                               textColor=HexColor(body),splitLongWords=False)
            p=Paragraph(render_line(block),sty)
            _,height=p.wrap(width,900)
            if draw: p.drawOn(c,L,y-height)
            y-=height+8
    return y+8
for i,page in enumerate(pages,1):
    for t in range(125,94,-1):
        if layout(i,page,t/10)>57: break
    y=layout(i,page,t/10,True)
    print(i,"font",t/10,"bottom",round(y,1))
    assert y>55
    c.showPage()
c.save()
print(target)
