"""Build the illustrated reading notes from REVIEW.md on Windows."""
from pathlib import Path
import math
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
import re
import html

root=Path(__file__).resolve().parent
pages=(root/"REVIEW.md").read_text(encoding="utf8").split("\n## ")[1:]
outfile=root/"output/pdf/002_D24_construction.pdf"
outfile.parent.mkdir(exist_ok=True,parents=True)
for n,f in [("Body","cambria.ttc"),("Bold","cambriab.ttf"),("UI","segoeui.ttf"),
            ("Label","seguisb.ttf"),("Title","georgia.ttf")]:
    pdfmetrics.registerFont(TTFont(n,"C:/Windows/Fonts/"+f))
pdfmetrics.registerFontFamily("Body",normal="Body",bold="Bold")
W,H=A4
left=45
right=W-left
w=right-left
ink,body,teal,orange,muted,line,pale=[colors.HexColor(h) for h in
    ("#142E41","#203747","#006D67","#B34A24","#456170","#C8DAD9","#EEF5F3")]
c=Canvas(str(outfile),pagesize=A4,invariant=1)
c.setTitle("Paper 002 | Tri-Octagon D24 Geometry and the CP-Octant Ridge")
c.setAuthor("Codex | NGI research notebook")
def text(x,y,s,size=10,color=ink,font="UI",anchor="left"):
    c.setFillColor(color)
    c.setFont(font,size)
    assert all(ord(a) in pdfmetrics.getFont(font).face.charToGlyph for a in s),s
    {"left":c.drawString,"right":c.drawRightString,"middle":c.drawCentredString}[anchor](x,y,s)
def segment(x,y,X,Y,color=line,weight=.6):
    c.setStrokeColor(color)
    c.setLineWidth(weight)
    c.line(x,y,X,Y)
def rect(x,y,width,high):
    c.setFillColor(pale)
    c.rect(x,y,width,high,fill=1,stroke=0)
def arrow(x,y,X,Y,color):
    segment(x,y,X,Y,color,1.4)
    t=math.atan2(Y-y,X-x)
    for a in (t+.4,t-.4):
        segment(X,Y,X-6*math.cos(a),Y-6*math.sin(a),color,1.4)
def figure(y):
    a=left+119
    b=left+354
    z=y-89
    text(a,y-12,"TRANSVERSE PLANE",9.4,teal,"Label","middle")
    text(b+12,y-12,"SIDE VIEW AT AZIMUTH ψ",9.4,teal,"Label","middle")
    segment(left+w/2,y-5,left+w/2,y-168)
    segment(a-57,z,a+57,z)
    segment(a,z-57,a,z+57)
    c.setStrokeColor(muted)
    c.circle(a,z,52,stroke=1,fill=0)
    for k in range(24):
        t=math.pi*k/12
        c.setFillColor(orange if k in (6,18) else teal)
        c.circle(a+52*math.cos(t),z+52*math.sin(t),3.1 if k in (6,18) else 1.9,fill=1,stroke=0)
    text(a,z+61,"+90°",9.2,orange,"Label","middle")
    text(a,z-67,"−90°",9.2,orange,"Label","middle")
    text(a+61,z-3,"0°",9.5,muted)
    text(a,z+6,"24 nodes",10.4,ink,"Label","middle")
    text(a,z-12,"15° apart",10,muted,"UI","middle")
    Z=z-38
    segment(b-66,Z,b+96,Z,muted)
    arrow(b,Z,b,Z+93,teal)
    text(b-13,Z+89,"u",12,teal,"Body")
    T=.5
    X,Y=b+93*math.sin(T),Z+93*math.cos(T)
    c.saveState()
    c.setDash(3,3)
    segment(X,Y,X,Z,muted,.85)
    segment(X,Y,b,Y,muted,.85)
    c.restoreState()
    arrow(b,Z,X,Y,orange)
    text(X+6,Y,"ν₂",13,orange,"Body")
    c.setStrokeColor(muted)
    c.setLineWidth(.75)
    c.arc(b-27,Z-27,b+27,Z+27,90-math.degrees(T),math.degrees(T))
    text(b+7,Z+32,"ε",11,muted,"Body")
    segment(b,Z,b+96,Z,teal,1.1)
    text(b+99,Z-3,"t",12,teal,"Body")
    text(b+21,Z-18,"sin ε",11,ink,"Body","middle")
    text(b-7,Z+39,"cos ε",11,ink,"Body","right")
    text(b+12,y-168,"Tilt exaggerated to show the components.",8.6,muted,"UI","middle")
def layout(pg,s,sz,draw):
    title,s=s.split("\n",1)
    title=title.split(" | ")[1]
    y=H-43
    if draw:
        c.bookmarkPage("p"+str(pg))
        c.addOutlineEntry(title,"p"+str(pg))
        text(left,y,"NGI    /    PAPER  002",9.3,teal,"Label")
        text(right,y,"BASE CONSTRUCTION    /    24 DEC 2026",8.8,muted,"Label","right")
        segment(left,y-10,right,y-10,teal,1.1)
        text(left,y-46,title,23.5,ink,"Title")
        segment(left,44,right,44)
        text(left,27,"TRI-OCTAGON     /     RESEARCH NOTEBOOK",8.5,muted,"Label")
        text(right,27,"0%d     /     04"%pg,9,teal,"Label","right")
    y-=65
    if pg==1:
        if draw:
            text(left,y-7,"Tri-Octagon D24 Geometry and the CP-Octant Ridge",12.6,teal,"Label")
            text(left,y-23,"Hilmir F. Halldórsson and GPT-5    /    1 November 2025    /    23 pages",9.8,muted)
        y-=40
    for block in s.strip().split("\n\n"):
        if block.startswith("[Figure"):
            if draw: figure(y)
            y-=184
        elif block.startswith("> "):
            rows=block.splitlines()
            depth=22*len(rows)+13
            if draw:
                rect(left,y-depth,w,depth)
                segment(left,y,left,y-depth,teal,1.8)
                for j,row in enumerate(rows):
                    text(W/2,y-21-22*j,row[2:],13.1,ink,"Body","middle")
            y-=depth+12
        elif block.startswith("### "):
            if draw: text(left,y-15,block[4:],14,ink,"Label")
            y-=24
        elif block.startswith("|"):
            for j,row in enumerate(block.splitlines()):
                if j==1: continue
                if draw:
                    if j==0: rect(left,y-23,w,23)
                    for k,val in enumerate(row.strip("|").split("|")):
                        text(left+9+w*(0,.30,.72)[k],y-15,val.strip(),10.6,teal if j==0 else ink,
                             "Label" if j==0 else "UI")
                    segment(left,y-23,right,y-23)
                y-=23
            y-=12
        else:
            t=re.sub(r"\*\*(.*?)\*\*",r"<b>\1</b>",html.escape(block))
            t=t.replace("Uμ₃","U<sub>μ3</sub>")
            par=Paragraph(t,ParagraphStyle("p",fontName="Body",fontSize=sz,leading=sz*1.36,textColor=body))
            _,h=par.wrap(w,H)
            if draw: par.drawOn(c,left,y-h)
            y-=h+10
    return y+10
for i,src in enumerate(pages,1):
    for fs in range(129,99,-1):
        if layout(i,src,fs/10,False)>60: break
    bottom=layout(i,src,fs/10,True)
    print(i,fs/10,bottom)
    assert bottom>57
    c.showPage()
c.save()
