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
outfile=root/"output/pdf/005_VPQW_golden_ratio.pdf"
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
c.setTitle("Supplement 005 | VPQW §6.2 | The geometry of the golden ratio")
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
import math
measure=json.loads((root/"results.json").read_text(encoding="utf8"))["section_6_2"]
def original(y):
    def fraction(x,n,d,width,color):
        text(x,y+6,n,16.5,color,"Body","middle")
        segment(x-width/2,y,x+width/2,y,color,1)
        text(x,y-17,d,16.5,color,"Body","middle")
    m=W/2
    fraction(m-86,"φ","√3",34,ink)
    text(m-49,y-5,"=",18,ink,"Body","middle")
    fraction(m-14,"√3","3",31,ink)
    text(m+15,y-10,"(",34,ink,"Body","middle")
    fraction(m+36,"1","2",18,teal)
    text(m+59,y-5,"+",17,ink,"Body","middle")
    fraction(m+88,"√5","2",29,orange)
    text(m+116,y-10,")",34,ink,"Body","middle")
    text(right-16,y-4,"(9)",11.8,muted,"Body","right")

def figure(y,pg):
    if pg==1:
        x0=left+75
        phi=float(measure["phi"]["decimal"])
        scale=(w-89)/phi
        factor=float(measure["common_factor"]["decimal"])
        text(left,y-13,"THE SAME TWO TERMS AT TWO SCALES",9.3,teal,"Label")
        for i, (row,pieces,labels) in enumerate((
            ("φ",(.5,math.sqrt(5)/2),("1/2","√5 / 2")),
            ("φ / √3",tuple(float(x["decimal"]) for x in measure["terms"]),("√3 / 6","√15 / 6"))
        )):
            v=y-42-60*i
            text(left+56,v-4,row,13.4,ink,"Body","right")
            x=x0
            for k,(val,lab) in enumerate(zip(pieces,labels)):
                width=val*scale
                c.setFillColor([teal,orange][k])
                c.rect(x,v-13,width,26,fill=1,stroke=0)
                text(x+width/2,v-4.2,lab,12.6,colors.white,"Body","middle")
                x+=width
        for z,col in ((.5,teal),(phi,orange)):
            xa,xb=x0+z*scale,x0+z*factor*scale
            c.saveState()
            c.setDash(2,2)
            segment(xa,y-56,xb,y-88,col,.8)
            c.restoreState()
        segment(x0,y-56,x0,y-88,line,.8)
        text(x0+scale*phi*.52,y-76,"× √3 / 3",12,muted,"Body","middle")
        for xpos,t in ((x0,"0"),(x0+scale,"1"),(x0+scale*phi,"φ")):
            segment(xpos,y-126,xpos,y-132,muted,.65)
            text(xpos,y-144,t,10,muted,"Body","middle")
        segment(x0,y-129,x0+scale*phi,y-129,muted,.65)
    elif pg==2:
        text(left,y-12,"VESICA PISCIS",9.3,teal,"Label")
        text(left+313,y-12,"HALF OF THE UPPER TRIANGLE",9.3,teal,"Label")
        segment(left+292,y-2,left+292,y-174,line)
        x,v,r=left+117,y-99,72
        h=r*math.sqrt(3)/2
        a,b=x-r/2,x+r/2
        c.saveState()
        path=c.beginPath()
        path.circle(a,v,r)
        c.clipPath(path,stroke=0)
        c.setFillColor(pale)
        c.circle(b,v,r,fill=1,stroke=0)
        c.restoreState()
        for side in (a,b):
            c.setStrokeColor(muted)
            c.setLineWidth(.95)
            c.circle(side,v,r,stroke=1,fill=0)
            segment(side,v,x,v+h,teal,1.35)
            segment(side,v,x,v-h,teal,1.1)
        segment(x,v-h,x,v+h,orange,1.5)
        segment(a,v,b,v,teal,1.7)
        for px,py,col in [(a,v,teal),(b,v,teal),(x,v+h,orange),(x,v-h,orange)]:
            c.setFillColor(col)
            c.circle(px,py,2.5,fill=1,stroke=0)
        text(a-10,v-4,"A",11,teal,"Body","right")
        text(b+10,v-4,"B",11,teal,"Body")
        text(a-2,v+30,"r",12,teal,"Body")
        for sign in (-1,1):
            segment(x+4,v+sign*h,x+141,v+sign*h,line,.7)
            segment(x+137,v+sign*h,x+145,v+sign*h,orange,1)
            segment(x+141,v+sign*h,x+141,v+sign*10,orange,1)
        text(x+141,v-4,"H = √3 r",11.3,orange,"Body","middle")
        text(x,y-187,"AB = W = r",11,teal,"Body","middle")
        x,v=left+353,y-145
        u=55
        h=u*math.sqrt(3)
        path=c.beginPath()
        path.moveTo(x,v)
        path.lineTo(x+u,v)
        path.lineTo(x,v+h)
        path.close()
        c.setFillColor(pale)
        c.drawPath(path,fill=1,stroke=0)
        segment(x,v,x+u,v,teal,1.5)
        segment(x,v,x,v+h,orange,1.5)
        segment(x,v+h,x+u,v,ink,1.2)
        segment(x+7,v,x+7,v+7,muted,.8)
        segment(x+7,v+7,x,v+7,muted,.8)
        text(x-8,v+h/2-4,"H/2",11.5,orange,"Body","right")
        text(x+u/2+8,v+h/2,"r",13,ink,"Body")
        text(x+u/2,v-16,"r/2",11.5,teal,"Body","middle")
        text(x+u/2,y-187,"(H/2)² + (r/2)² = r²",11,ink,"Body","middle")
    else:
        raise ValueError(pg)

def equation(y,s):
    assert pdfmetrics.stringWidth(s,"Body",13.1)<w-16
    text(W/2,y,s,13.1,ink,"Body","middle")
def layout(pg,s,sz,draw):
    title,s=s.split("\n",1)
    title=title.split(" | ")[1]
    y=H-43
    if draw:
        c.bookmarkPage("p"+str(pg))
        c.addOutlineEntry(title,"p"+str(pg))
        text(left,y,"NGI    /    SUPPLEMENT  005",9.3,teal,"Label")
        text(right,y,"BASE CONSTRUCTION    /    24 DEC 2026",8.8,muted,"Label","right")
        segment(left,y-10,right,y-10,teal,1.1)
        text(left,y-46,title,23.5,ink,"Title")
        segment(left,44,right,44)
        text(left,27,"TRI-OCTAGON     /     RESEARCH NOTEBOOK",8.5,muted,"Label")
        text(right,27,"0%d     /     02"%pg,9,teal,"Label","right")
    y-=65
    if pg==1:
        if draw:
            text(left,y-7,"Vesica Piscis Quantum Wavefunction (VPQW)",12.8,teal,"Label")
            text(left,y-23,"A Novel Geometric Approach to Quantum Systems     /     §6.2, page 3",11.5,teal,"Body")
            text(left,y-40,"Hilmir Frímann Halldórsson, ChatGPT (AI Assistant), Roary (Cat)    /    28 February 2025",9.8,muted)
        y-=57
    for block in s.strip().split("\n\n"):
        if block.startswith("[Figure"):
            if draw: figure(y,pg)
            y-=153 if pg==1 else 201
        elif block.startswith("> φ / √3 = (√3 / 3)"):
            if draw:
                rect(left,y-59,w,59)
                segment(left,y,left,y-59,teal,1.8)
                original(y-29)
            y-=69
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
        else:
            t=re.sub(r"\*\*(.*?)\*\*",r"<b>\1</b>",html.escape(block))
            for phrase in ("(√3, φ)","√5 / 2","equation (9)","§6.2","(H/2)² = r² − (r/2)²","python -B verify.py","conda activate torment"):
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
