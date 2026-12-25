"""Notebook 038 static figures from archived records and local controls."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
OUT=Path(__file__).resolve().parent
ink="#13283a"; slate="#475d70"; teal="#007e78"; blue="#345aa3"; coral="#b54328"; grid="#dce4e7"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10.5,"text.color":ink,
    "axes.labelcolor":slate,"xtick.color":slate,"ytick.color":slate,
    "axes.spines.right":False,"axes.spines.top":False,"axes.edgecolor":"#a2b4be",
    "xtick.major.size":0,"ytick.major.size":0,"axes.axisbelow":True})
def heading(fig,title,desc):
    fig.text(.065,.944,title,fontsize=21,weight='bold')
    fig.text(.066,.899,desc,fontsize=11.6,color=slate)
def label(fig,x,y,s):
    fig.text(x,y,s,weight="bold",fontsize=13)
def save(fig,name):
    fig.savefig(OUT/name,dpi=145,facecolor="white")
    plt.close(fig)
f=plt.figure(figsize=(11.4,7.7))
heading(f,"What survives a merger?","Three groups keep different mean amplitudes while their short-term fluctuations track one another.")
df=pd.read_csv(OUT/"triple.csv")
label(f,.066,.825,"01    Group means after joining")
label(f,.55,.825,"02    Same records, centered")
for i,left in enumerate([.092,.577]):
    ax=f.add_axes((left,.585,.37,.20))
    ax.grid(axis="y",color=grid)
    for j,(key,c) in enumerate(zip("ABC",[teal,coral,blue])):
        y=df[key].values[-50:]
        vals=(y-y.mean())*1000 if i else y
        ax.plot(np.arange(251,301),vals,color=c,label=key,lw=[2.2,1.7,1.3][j],ls=["-","--",":"][j] if i else "-")
        if not i:
            ax.text(300.8,vals[-1],key,color=c,va="center",weight="bold")
    ax.set_xlim(251,300)
    ax.set_xticks([251,260,270,280,290,300])
    ax.set_xlabel("Pass after joining")
    if i: ax.set_ylabel("Deviation  ×  1,000")
    else: ax.set_ylabel("Mean |R|")
label(f,.066,.452,"03    Original drive timing")
label(f,.55,.452,"04    Matched drive timing")
df=pd.read_csv(OUT/'merger.csv')
for left,key,c in [(.092,"replay",coral),(.577,"sine_clock_200",teal)]:
    ax=f.add_axes((left,.185,.37,.223))
    ax.grid(axis="y",color=grid)
    x,y=df.delta_L,df[key]
    ax.scatter(x,y,color=c,s=43,edgecolors="white",lw=.8,zorder=3)
    ab=np.polyfit(x,y,1)
    ax.plot([x.min(),x.max()],np.polyval(ab,[x.min(),x.max()]),color=c,alpha=.76)
    ax.text(.055,.13 if key=="replay" else .86,'r = %+.3f'%x.corr(y),transform=ax.transAxes,color=c,weight='bold')
    ax.set_ylim(.1720,.17418)
    ax.set_yticks([.172,.173,.174])
    ax.set_xticks([-.184,-.180,-.176,-.172,-.168])
    ax.set_ylabel("Final mean |R|")
    ax.set_xlabel("Incoming bound difference  ΔL")
f.text(.066,.065,"Lower panels show 10 timings of the same seed pair. Each point averages the final 30 of 150 passes.",color=slate,fontsize=10)
f.text(.066,.033,"Only the imposed sine phase changes between the panels. Initial states and noise draws match for each pair.",color=slate,fontsize=10)
save(f,"merger.png")

f=plt.figure(figsize=(11.4,6.85))
heading(f,"Two triangles, one compass reading","Both samples give orientation class 2. The amplitude of the third harmonic reveals how much has changed.")
d=pd.read_csv(OUT/"compass.csv")
with np.load(OUT.parent/"TriOcta_Lab/data/probe.npz",allow_pickle=False) as a: values=a["rows"]
for left,n in [(.055,402),(.54,770)]:
    v=values[n,28:].reshape(3,6)
    angle=np.angle(v[:,3]+1j*v[:,4])
    row=d[(d.receiver=="gravity")&(d.step==n)].iloc[0]
    z=row.Re_H3+1j*row.Im_H3
    label(f,left+.012,.816,"Step %d    ·    |H₃| = %.3f"%(n,abs(z)))
    ax=f.add_axes((left+.098,.457,.207,.338))
    ax.set_aspect("equal")
    ax.set_xlim(-1.12,1.12); ax.set_ylim(-1.12,1.12); ax.axis("off")
    ax.add_patch(plt.Circle((0,0),1,ec="#c7d6dc",fill=False,lw=1.2))
    for radii,c,style in [(np.deg2rad([60,180,300]),coral,'--'),(angle,teal,'-')]:
        x,y=np.cos(radii),np.sin(radii)
        ax.plot(np.r_[x,x[0]],np.r_[y,y[0]],ls=style,color=c,lw=1.4,alpha=.6)
        for xx,yy in zip(x,y):
            ax.plot([0,xx],[0,yy],color=c,ls=style,lw=1.5)
            ax.scatter(xx,yy,color=c,s=39)
    ax.scatter(0,0,s=15,color=ink,zorder=4)
    ax=f.add_axes((left+.047,.165,.37,.19))
    u=np.arange(361)
    theta=angle[:,None]+np.deg2rad(u)
    raw=(np.sin(theta)+.37*np.cos(3*theta)).mean(0)
    clean=.37*np.real(z*np.exp(3j*np.deg2rad(u)))
    ax.grid(color=grid,axis="y")
    ax.plot(u,raw,color="#738895",lw=1.9)
    ax.plot(u,clean,color=blue,lw=2.5)
    ax.set_ylim(-1.1,1.1)
    ax.set_yticks([-1,0,1])
    ax.set_xlim(0,360);ax.set_xticks([0,60,120,180,240,300,360])
    ax.set_xlabel("Heading rotation (degrees)")
    ax.set_ylabel("Fingerprint")
f.text(.067,.418,"Commanded headings",color=coral,weight="bold")
f.text(.273,.418,"Received headings",color=teal,weight="bold")
f.text(.553,.418,"Raw fingerprint",color="#627986",weight="bold")
f.text(.73,.418,"Three-turn average",color=blue,weight="bold")
f.text(.066,.044,"Averaging at 0°, 120° and 240° cancels the first harmonic. The remaining curve has amplitude 0.37 |H₃|.",color=slate)
save(f,"compass.png")
