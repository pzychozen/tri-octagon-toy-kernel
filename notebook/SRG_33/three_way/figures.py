"""Independent redraw from the printed expressions. No image or data files required."""
from pathlib import Path
from math import sqrt, pi, e, atanh, tanh
from fractions import Fraction as Q
import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
import numpy as np
out = Path(__file__).resolve().parent
blue, green, rust, ink, pale = "#194C86","#007164","#B84016","#17304A","#D5DFE5"
plt.rcParams.update({"font.family":"Arial","font.size":9,"pdf.fonttype":42,
                     "text.color":ink,"xtick.color":ink,"ytick.color":ink,
                     "axes.edgecolor":"#A9BBC3", "axes.labelcolor":ink,
                     "axes.spines.top":False,"axes.spines.right":False,
                     "xtick.major.size":2.4,"ytick.major.size":2.4,
                     "path.simplify":False})
def F(A,B,y):
    return (A*y*y-B*y+1)/(y*y-B*y+A)
def style(ax,xlim,ylim,xt,yt):
    ax.set(xlim=xlim,ylim=ylim,xticks=xt,yticks=yt)
    ax.set_axisbelow(True)
    ax.grid(axis="y",color=pale,lw=.55)
    ax.axhline(0,color="#849AAC",lw=.8)
    ax.tick_params(pad=3)
def traces(ax,xlim,A,B,c,inverse):
    # Split precisely at the real poles of the displayed quotient.
    breaks=[xlim[0],xlim[1]]
    if B*B>=4*A:
        for sign in (-1,1):
            root=(B+sign*sqrt(B*B-4*A))/(2*(A if inverse else 1))
            if root>=0:
                for x in (-sqrt(root),sqrt(root)):
                    if xlim[0]<x<xlim[1]: breaks.append(x)
    breaks=sorted(breaks)
    for lo,hi in zip(breaks,breaks[1:]):
        x=np.linspace(lo+1e-7,hi-1e-7,500)
        v=F(A,B,x*x)
        ax.plot(x,1/v if inverse else v,color=c,lw=1.35,
                linestyle=(0,(3,2)) if inverse else "-",zorder=3)
def note(ax,s,point,label,c=ink):
    ax.annotate(s,point,xytext=label,ha="center",va="center",fontsize=8.7,color=c,
                arrowprops=dict(arrowstyle="-",color=c,shrinkB=4,lw=.75),zorder=9)
def save(fig,name):
    fig.savefig(out/(name+".pdf"),metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)
u=(10-sqrt(19))/9
x0=sqrt(u)
v0=F(9,9,u)
assert abs(-9*u*u+20*u-9)<1e-12 and v0<0 and abs(v0+1)>.7
assert F(9,9,Q(9,121))==Q(5569,122049)
assert F(9,9,Q(121,9))==Q(122049,5569)
assert abs(atanh(0.5)/(0.5)-np.log(3))<1e-14 and abs(tanh(np.log(3)*.5)-.5)<1e-14
print(f"stationary x={x0:.12f}  value={v0:.12f}  reciprocal={1/v0:.12f}")
fig=plt.figure(figsize=(7.05,3.08))
left=fig.add_axes([.059,.144,.511,.665])
right=fig.add_axes([.655,.144,.328,.665])
for ax,xc,xt,tag in [(left,(-1.27,1.27),[-1,-.5,0,.5,1],"A    Both coefficient pairs"),
                     (right,(.565,1.083),[.6,.7,.8,.9,1],"B    $f_1$ and $1/f_1$ near the minimum")]:
    style(ax,xc,(-1.4,5.8) if ax is left else (-1.22,2.44),xt,
          [-1,0,1,2,3,4,5] if ax is left else [-1,0,1,2])
    ax.axhline(1,color="#6E8295",lw=.88,ls=(0,(2,2)))
    ax.axhline(-1,color="#6E8295",lw=.88,ls=(0,(2,2)))
    ax.set_title(tag,loc="left",fontsize=9.5,fontweight="bold",pad=5,color=ink)
    ax.text(1.005,-.10,"x",transform=ax.transAxes,fontstyle="italic")
    for A,B,color in ([(pi,e,green),(9,9,blue)] if ax is left else [(9,9,blue)]):
        for inv in (False,True):
            traces(ax,xc,A,B,color,inv)
    ax.scatter([-1,1],[1,1],color=ink,s=26,edgecolor="white",linewidth=.70,zorder=7)
    ax.scatter([x0],[v0],color=rust,marker="D",s=23,edgecolor="white",linewidth=.6,zorder=7)
note(right,"(1, 1)",(1,1),(.78,1.43))
note(right,"local minimum",(x0,v0),(.716,-.735),rust)
fig.legend(handles=[Line2D([],[],color=c,ls=ls,lw=1.5,label=s) for c,ls,s in
           [(blue,"-","$f_1$"),(blue,"--","1/$f_1$"),(green,"-","$f_2$"),(green,"--","1/$f_2$")]]
           +[Line2D([],[],ls="",color=ink,marker="o",ms=5,label="crossing"),
             Line2D([],[],ls="",color=rust,marker="D",ms=4.4,label="turning point")],
           loc="upper center",bbox_to_anchor=(.50,1.02),ncol=6,frameon=False,
           handlelength=1.85,columnspacing=1.25,handletextpad=.45)
save(fig,"crossings")
fig=plt.figure(figsize=(7.05,1.97))
ax=fig.add_axes([.060,.20,.908,.740])
style(ax,(0,3.46),(-1.16,1.16),[0,.5,1,1.5,2,2.5,3],[-1,-.5,0,.5,1])
for yy in (-1,1):
    ax.axhline(yy,color="#6E8295",lw=.9,ls=(0,(2,2)))
ax.axvline(1,color=pale,lw=.8)
lam=np.tanh(np.linspace(1e-6,4,1200))
gain=np.arctanh(lam)/lam
for s in (-1,1):ax.plot(np.r_[1.,gain],np.r_[0.,s*lam],color=green,lw=1.6)
ax.plot([0,1],[0,0],lw=1.65,color=green)
ax.plot([1,3.46],[0,0],lw=1.35,color=rust,ls=(0,(3,2)))
ax.scatter([1,np.log(3)],[0,.5],s=[18,23],color=ink,zorder=7)
note(ax,"(ln 3,  1/2)",(np.log(3),.5),(.58,.72))
ax.text(2.35,.19,"unstable zero",color=rust)
ax.text(2.35,-.72,"stable branches",color=green)
ax.text(1.009,-.10,"Γ",transform=ax.transAxes)
ax.text(-.048,1.017,"λ*",transform=ax.transAxes)
save(fig,"equilibria")
