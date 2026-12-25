"""Build the illustrated reading notes from REVIEW.md on Windows."""
from pathlib import Path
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
outfile=root/"output/pdf/004_Asymmetry_construction.pdf"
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
c.setTitle("Paper 004 | Twelve-Phase Symmetry from the Interaction of √3 and φ")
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

import json
measure=json.loads((root/"results.json").read_text(encoding="utf8"))
def figure(y,pg):
    if pg==1:
        x0,x1=left+35,right-35
        v=y-92
        lo,hi=.081,.084
        def at(z): return x0+(x1-x0)*(z-lo)/(hi-lo)
        assert abs(at(.082)-(x0+(x1-x0)/3))<1e-9
        assert abs(at(.083)-(x0+2*(x1-x0)/3))<1e-9
        a=at(float(measure["pp7_9_twelve"]["theta"]))
        b=at(1/12)
        text(left,y-16,"DISTANCE FROM ONE TWELFTH",9.4,teal,"Label")
        text(right,y-16,"Enlarged scale",9.4,muted,"UI","right")
        segment(x0,v,x1,v,muted,1)
        for i in range(13):
            z=lo+(hi-lo)*i/12
            x=at(z)
            segment(x,v-6 if i%4==0 else v-3,x,v+3,muted,.8)
            if not i%4: text(x,v-21,"%.3f"%z,9.5,muted,"UI","middle")
        segment(a,v,b,v,teal,2.2)
        for x,lab,num,col in ((a,"θ(√3, φ)","0.08141460",teal),(b,"1/12","0.08333333…",orange)):
            segment(x,v,x,v+24,col,1.1)
            c.setFillColor(col)
            c.circle(x,v,3.6,fill=1,stroke=0)
            text(x,v+46,lab,12.4,col,"Body","middle")
            text(x,v+30,num,10.8,col,"Label","middle")
        mid=(a+b)/2
        segment(a+8,v+16,b-8,v+16,line,.8)
        for k in (-1,1):
            segment(a+8,v+16,a+13,v+16+3*k,teal,.8)
            segment(b-8,v+16,b-13,v+16+3*k,teal,.8)
        text(mid,v+23,"Gap of 0.00191873",10.6,ink,"Label","middle")
    elif pg==4:
        x0,x1=left+119,right-22
        def at(z): return x0+(x1-x0)*z/.09
        text(left,y-13,"DOUBLING BOTH INPUTS",9.4,teal,"Label")
        text(right,y-13,"Equation (1)",9.4,muted,"UI","right")
        for i in range(4):
            x=at(i*.03)
            segment(x,y-28,x,y-94,line,.7)
            text(x,y-108,"%.2f"%(i*.03),9,muted,"UI","middle")
        for i,lab in enumerate(("θ(√3, φ)","θ(2√3, 2φ)")):
            color=teal if not i else ink
            value=float(measure["p6_symmetry"]["theta_at_"+str(i+1)])
            v=y-43-34*i
            text(left,v-4,lab,12.5,color,"Body")
            c.setFillColor(color)
            c.rect(x0,v-10,at(value)-x0,20,fill=1,stroke=0)
            text(at(value)-7,v-3.5,"%.8f"%value,10.1,colors.white,"Label","right")
    else:
        raise ValueError("Unexpected figure location")

def equation(y,s):
    # Keep the textual power notation in the Markdown source for plain-text readers.
    runs=[]
    for token in re.split(r"(\^\(\d+/\d+\))",s):
        if token:
            runs.append((token[2:-1],9.6,5.8) if token.startswith("^(") else (token,13.1,0))
    width=sum(pdfmetrics.stringWidth(t,"Body",size) for t,size,rise in runs)
    assert width < w-16
    x=(W-width)/2
    for t,size,rise in runs:
        text(x,y+rise,t,size,ink,"Body")
        x+=pdfmetrics.stringWidth(t,"Body",size)
def layout(pg,s,sz,draw):
    title,s=s.split("\n",1)
    title=title.split(" | ")[1]
    y=H-43
    if draw:
        c.bookmarkPage("p"+str(pg))
        c.addOutlineEntry(title,"p"+str(pg))
        text(left,y,"NGI    /    PAPER  004",9.3,teal,"Label")
        text(right,y,"BASE CONSTRUCTION    /    24 DEC 2026",8.8,muted,"Label","right")
        segment(left,y-10,right,y-10,teal,1.1)
        text(left,y-46,title,23.5,ink,"Title")
        segment(left,44,right,44)
        text(left,27,"TRI-OCTAGON     /     RESEARCH NOTEBOOK",8.5,muted,"Label")
        text(right,27,"0%d     /     04"%pg,9,teal,"Label","right")
    y-=65
    if pg==1:
        if draw:
            text(left,y-7,"Twelve-Phase Symmetry from the Interaction of √3 and φ",12.8,teal,"Label")
            text(left,y-23,"A Scale-Invariant Reciprocal-Asymmetry Ladder of {√3, φ, π, e}",11.5,teal,"Body")
            text(left,y-40,"Hilmir F. Halldórsson and ChatGPT 5    /    5 November 2025    /    9 pages",9.8,muted)
        y-=57
    for block in s.strip().split("\n\n"):
        if block.startswith("[Figure"):
            if draw: figure(y,pg)
            y-=131 if pg==1 else 123
        elif block.startswith("> "):
            rows=block.splitlines()
            depth=22*len(rows)+13
            if draw:
                rect(left,y-depth,w,depth)
                segment(left,y,left,y-depth,teal,1.8)
                for j,row in enumerate(rows):
                    equation(y-21-22*j,row[2:])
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
                        text(left+9+w*(0,.37,.68)[k],y-15,val.strip(),10.6,teal if j==0 else ink,
                             "Label" if j==0 else "UI")
                    segment(left,y-23,right,y-23)
                y-=23
            y-=12
        else:
            t=re.sub(r"\*\*(.*?)\*\*",r"<b>\1</b>",html.escape(block))
            t=t.replace("θ_lock","θ<sub>lock</sub>")
            for phrase in ("(√3, φ)","(√3, e)","(√2, φ)","(π, e)","(φ, e)","√(√3 φ)","python -B verify.py","conda activate torment"):
                t=t.replace(phrase,phrase.replace(" ","&nbsp;"))
            par=Paragraph(t,ParagraphStyle("p",fontName="Body",fontSize=sz,leading=sz*1.32,textColor=body))
            _,h=par.wrap(w,H)
            if draw: par.drawOn(c,left,y-h)
            y-=h+10
    return y+10
for i,src in enumerate(pages,1):
    for fs in range(125,99,-1):
        if layout(i,src,fs/10,False)>60: break
    bottom=layout(i,src,fs/10,True)
    print(i,fs/10,bottom)
    assert bottom>57
    c.showPage()
c.save()
