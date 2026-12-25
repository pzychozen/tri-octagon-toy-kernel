"""Recreate the two views in the carrier review."""
from experiment import HERE
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import csv

def read(name):
    with (HERE/name).open() as f:
        return list(csv.DictReader(f))
def series(rows,k):
    return np.array([float(r[k]) for r in rows])

ink="#172e46"; grey="#4b627a"; bg="#f7f9fc"; green="#007466"; plum="#994672"; grid="#dce4ed"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":11,"axes.spines.top":False,
    "axes.spines.right":False,"axes.spines.left":False,"axes.spines.bottom":False,
    "axes.labelcolor":grey,"text.color":ink,"xtick.color":grey,"ytick.color":grey,
    "axes.facecolor":bg,"figure.facecolor":bg,"xtick.major.size":0,"ytick.major.size":0})
f=plt.figure(figsize=(13.4,7.2))
f.text(.049,.94,"TRIOCTA LAB    /    RESEARCH 042      •      OSCILLATOR RESET",size=10,color=green,weight="bold")
f.text(.049,.862,"The ratio keeps the direction. The norm drives recovery.",size=22,weight="bold")
f.text(.049,.807,"96 signed trials   /   64 connected ticks   /   Both links off during recovery   /   One memory reset",color=grey,size=12)
f.text(.049,.726,"A   At disconnection",size=14,weight="bold")
f.text(.049,.677,"Relative amplitude change from B’s own starting ratio",color=grey,size=10.8)
a=f.add_axes([.09,.262,.36,.372])
rows=read('cut.csv')
v=series(rows,'ratio_vs_pre')*1e9
bit=series(rows,'bit')
a.axvspan(-1,1,color="#e2e9f3")
a.axvline(0,color=grey,linewidth=.8)
for sign,y,col,label in [(1,1,green,"A turned +0.025 rad"),(-1,0,plum,"A turned −0.025 rad")]:
    x=np.sort(v[bit==sign])
    a.scatter(x,y+np.tile([-.15,-.05,.05,.15],12),s=30,c=col,edgecolors=bg,linewidth=.65,zorder=3)
    a.text(-10.5,y+.32,label,c=col,size=11.2,weight="bold")
    a.text(10.5,y+.32,'48 / 48',ha="right",c=col,size=11.2,weight="bold")
a.set_xlim(-11,11);a.set_ylim(-.48,1.55)
a.set_xticks([-10,-5,0,5,10]);a.set_yticks([])
a.set_xlabel(r"Change in $\ln(r_2/r_0)$   (× 10⁻⁹)",labelpad=10)
a.grid(axis='x',color=grid,linewidth=.6)
f.text(.525,.726,"B   After resetting memory",size=14,weight="bold")
f.text(.525,.677,"Median memory difference multiplied by the assigned turn sign",color=grey,size=10.8)
with np.load(HERE/"traces.npz") as pack:
    dm=pack["delta"][:,:,:,0]*pack["params"][:,3,None,None]
def band(ax,k,scale,col,lab):
    z=dm[:,k]*scale
    med=np.median(z,axis=0)
    ax.fill_between(np.arange(257),z.min(axis=0),z.max(axis=0),color=col,alpha=.13,linewidth=0)
    ax.plot(med,c=col,lw=2.25,label=lab)
    ax.set_xlim(-2,258)
    ax.axhline(0,color=grey,lw=.65)
    ax.grid(axis="x",color=grid,linewidth=.65)
    ax.set_xticks([0,64,128,192,256])
    ax.set_axisbelow(True)
a=f.add_axes([.569,.476,.382,.153])
band(a,15,1e9,green,"Full")
a.plot(range(0,257,8),np.median(dm[:,1,::8],axis=0)*1.e9,marker="o",ls="none",ms=4,mfc=bg,mec=green)
a.set_ylim(-.4,7.5);a.set_yticks([0,3,6]);a.set_ylabel("ΔM × 10⁻⁹",size=10)
a.set_xticklabels([])
a.text(255,6.4,"Full state  ━    Norm only  ○",ha="right",color=green,size=10.8,weight="bold")
a.axhline(1,ls="--",color=green,lw=.8)
a=f.add_axes([.569,.262,.382,.15])
band(a,2,1e13,plum,"Relative magnitudes only")
a.set_ylim(-4.2,.32);a.set_yticks([-4,-2,0]);a.set_ylabel("ΔM × 10⁻¹³",size=10)
a.set_xlabel("Free ticks after the reset",labelpad=10)
a.text(255,-3.42,"Relative magnitudes only",ha="right",color=plum,size=10.8,weight="bold")
f.text(.049,.107,"The shaded strip at left marks ±10⁻⁹. At right, bands span all trials and the dashed line marks the original 10⁻⁹ readout threshold.",color=grey,size=10.4)
f.text(.049,.062,"The lower trace uses units of 10⁻¹³. Its sign opposes the full response, and its entire range lies below the original threshold.",color=ink,size=10.5,weight='bold')
f.savefig(HERE/"carriers.png",dpi=135)
plt.close(f)
