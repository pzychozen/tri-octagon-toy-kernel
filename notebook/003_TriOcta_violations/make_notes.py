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
outfile=root/"output/pdf/003_Collapse_construction.pdf"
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
c.setTitle("Paper 003 | The 9-Form / 12-Phase Structure of Collapse Dynamics")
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

def figure(y,pg):
    if pg==1:
        text(left+113,y-12,"NINE IDENTITY FORMS",9.4,teal,"Label","middle")
        text(left+372,y-12,"PHASE AROUND ONE TURN",9.4,teal,"Label","middle")
        segment(left+243,y-8,left+243,y-169)
        for i,name in enumerate(("Void","Circle","Line","Triangle","Square","Pentagon","Hexagon","Heptagon","Octagon")):
            x=left+38+75*(i%3)
            v=y-37-48*(i//3)
            c.setStrokeColor(ink)
            c.setLineWidth(1.25)
            if i==1: c.circle(x,v,11.5,fill=0)
            elif i==2: segment(x-13,v,x+13,v,ink,1.3)
            elif i:
                pts=[(x+12*math.cos(2*math.pi*k/i),v+12*math.sin(2*math.pi*k/i)) for k in range(i)]
                for p,q in zip(pts,pts[1:]+pts[:1]): segment(*p,*q,ink,1.2)
            else: text(x,v-2.5,"no boundary",8.2,muted,"UI","middle")
            text(x,v-24,name,9.7,muted,"UI","middle")
        x=left+372
        v=y-84
        c.setStrokeColor(line)
        c.circle(x,v,52,fill=0)
        for i in range(24):
            a=i*math.pi/12
            px,py=x+52*math.cos(a),v+52*math.sin(a)
            if i%2==0:
                c.setFillColor(teal)
                c.circle(px,py,3,fill=1,stroke=0)
            else:
                c.setFillColor(orange)
                c.rect(px-2.2,py-2.2,4.4,4.4,fill=1,stroke=0)
        text(x,v+4,"12 rotations",10.3,teal,"Label","middle")
        text(x,v-11,"30° apart",9.4,muted,"UI","middle")
        text(x,v-72,"Squares mark the 15° half-steps.",9.4,orange,"Label","middle")
    else:
        # Direct graph of the paper's angular factor. No fitted parameters.
        x0,x1=left+41,right-13
        v=y-78
        amp=38
        text(left,y-12,"THE MODULATION OVER A FULL TURN",9.3,teal,"Label")
        text(right,y-12,"cos(12ϕ)",11,ink,"Body","right")
        for h,val in [(-1,"−1"),(0,"0"),(1,"+1")]:
            text(x0-10,v+h*amp-3,val,9,muted,"UI","right")
            segment(x0,v+h*amp,x1,v+h*amp,line if h else muted,.6)
        for j in range(0,361,60):
            dx=x0+(x1-x0)*j/360
            segment(dx,v-amp,dx,v+amp,line,.45)
            text(dx,v-amp-17,str(j)+"°",8.9,muted,"UI","middle")
        c.setStrokeColor(ink)
        c.setLineWidth(1.15)
        trace=c.beginPath()
        trace.moveTo(x0,v+amp)
        for i in range(1,1441):
            trace.lineTo(x0+(x1-x0)*i/1440,v+amp*math.cos(i*math.pi/60))
        c.drawPath(trace)
        for k in range(25):
            dx=x0+(x1-x0)*k/24
            c.setFillColor(orange if k%2 else teal)
            c.circle(dx,v+amp*(-1)**k,2.6,stroke=0,fill=1)
        text(W/2,y-155,"Neighboring extrema are 15° apart. Successive peaks are 30° apart.",10,muted,"UI","middle")
def layout(pg,s,sz,draw):
    title,s=s.split("\n",1)
    title=title.split(" | ")[1]
    y=H-43
    if draw:
        c.bookmarkPage("p"+str(pg))
        c.addOutlineEntry(title,"p"+str(pg))
        text(left,y,"NGI    /    PAPER  003",9.3,teal,"Label")
        text(right,y,"BASE CONSTRUCTION    /    24 DEC 2026",8.8,muted,"Label","right")
        segment(left,y-10,right,y-10,teal,1.1)
        text(left,y-46,title,23.5,ink,"Title")
        segment(left,44,right,44)
        text(left,27,"TRI-OCTAGON     /     RESEARCH NOTEBOOK",8.5,muted,"Label")
        text(right,27,"0%d     /     04"%pg,9,teal,"Label","right")
    y-=65
    if pg==1:
        if draw:
            text(left,y-7,"The 9-Form / 12-Phase Structure of Collapse Dynamics",12.6,teal,"Label")
            text(left,y-23,"Hilmir F. Halldórsson and GPT-5    /    5 November 2025    /    18 pages",9.8,muted)
        y-=40
    for block in s.strip().split("\n\n"):
        if block.startswith("[Figure"):
            if draw: figure(y,pg)
            y-=172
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
                        text(left+9+w*(0,.23,.735)[k],y-15,val.strip(),10.6,teal if j==0 else ink,
                             "Label" if j==0 else "UI")
                    segment(left,y-23,right,y-23)
                y-=23
            y-=12
        else:
            t=re.sub(r"\*\*(.*?)\*\*",r"<b>\1</b>",html.escape(block))
            t=t.replace("κᵖ","κ<super>p</super>")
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
