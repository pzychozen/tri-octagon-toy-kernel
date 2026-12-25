"""Derived deterministic values for notebook 034, separate from the original logs."""
import csv
import math
import zipfile
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
from matplotlib.path import Path as Curve
from matplotlib.ticker import StrMethodFormatter
import numpy as np
from check_archive import contrast, mp, rows

here = Path(__file__).resolve().parent
E = mp.pi + 1
beta = mp.e / E
theta = mp.acos(beta)/2
names = {1:"B only", 2:"Antisymmetric"}


def angle_change(k, exp):
    d = mp.mpf(10)**-k
    m, h = (0,1) if exp == 1 else (1,-1)
    dbeta = d*(h-m*beta)/(E+m*d)
    new = mp.acos(beta+dbeta)/2
    return -mp.asin(dbeta/(2*mp.sin(new+theta)))


def table():
    marks = []
    with zipfile.ZipFile(here/"log_runs.zip") as archive, (here/"phase_scan.csv").open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["protocol","k","delta","archived_backend","archived_logS_plus_diff_str",
                         "archived_logS_minus_diff_str","derived_logS_plus_diff","derived_logS_minus_diff",
                         "derived_theta_control_minus_special_rad","derived_theta_change_over_delta"])
        for exp in names:
            data = {(int(r["delta_exp"]),r["lock"]): r for r in rows(archive, exp, "per_rep") if r["side"]=="pos"}
            for k in range(1,1001):
                sp, sm = data[k,"plus"], data[k,"minus"]
                da = angle_change(k, exp)
                delta = mp.mpf(10)**-k
                values = (contrast(k,exp,"plus"), contrast(k,exp,"minus"), da, da/delta)
                writer.writerow([names[exp], k, sp["delta_str"], sp["backend"], sp["logS_diff_str"],
                                 sm["logS_diff_str"], *(mp.nstr(v,28) for v in values)])
                if k <= 2:
                    x = complex(sm["x_control"])
                    deg = math.degrees(math.atan2(x.imag,x.real))
                    assert abs(deg-float(mp.degrees(theta+da))) < 1e-12
                    marks.append((exp, float(delta), deg))
                if k in (1,16,20,21,500,1000):
                    with mp.workdps(k+65):
                        a, b = (mp.pi, mp.e+delta) if exp == 1 else (mp.pi+delta, mp.e-delta)
                        direct = (mp.acos(b/(a+1))-mp.acos(mp.e/(mp.pi+1)))/2
                        assert abs(direct/da-1) < mp.mpf("1e-55")
    return marks


def draw(marks):
    bg,fg,dim,grid = "#0c1522","#eff6fc","#adbed1","#2c4054"
    mint, violet, orange = "#5de5d3","#baa1ff","#ffb474"
    plt.rcParams.update({"font.family":"DejaVu Sans","text.color":fg,"axes.facecolor":bg,
                         "xtick.color":dim,"ytick.color":dim,"axes.labelcolor":dim,"font.size":11})
    fig = plt.figure(figsize=(14,6.7), facecolor=bg)
    label = fig.text
    label(.047,.915,"Three-way locks on the unit circle",size=23,weight="bold")
    label(.047,.859,"A = π    ·    B = e    /    Complex solutions of  f(x) = −1",color=dim,size=13)
    label(.047,.763,"01   Quarter-turn between conventions",size=14,weight="bold")
    label(.494,.763,"02   Movement along the circle",size=14,weight="bold")
    ax = fig.add_axes([.063,.163,.32,.55],aspect="equal")
    ax.axis("off")
    limit=1.19
    ax.set(xlim=(-limit,limit),ylim=(-limit,limit))
    ax.plot([-1.12,1.12],[0,0],color=grid,lw=1.2)
    ax.plot([0,0],[-1.12,1.12],color=grid,lw=1.2)
    ax.text(1.1,-.12,"1",color=dim)
    ax.text(-1.19,-.12,"−1",color=dim)
    ax.text(.05,1.08,"i",color=dim)
    ax.text(.05,-1.14,"−i",color=dim)
    T = np.linspace(0,2*np.pi,400)
    ax.plot(np.cos(T), np.sin(T),color="#657c96",lw=1.5)
    t=float(theta)
    for ang, col, marker in [(t,mint,"o"),(np.pi/2-t,violet,"D")]:
        u,v=np.cos(ang),np.sin(ang)
        ax.plot([u,-u,-u,u,u],[v,v,-v,-v,v],ls=(0,(4,5)),lw=1.2,color=col,alpha=.42)
        ax.scatter([u,-u,-u,u],[v,v,-v,-v],marker=marker,s=82,c=col,zorder=6)
    for angle,col in [(t,mint),(t+np.pi/2,violet)]:
        ax.plot([0,np.cos(angle)],[0,np.sin(angle)],color=col,lw=1.5)
    tt=np.linspace(t+.04,t+np.pi/2-.035,70)
    arc=Curve(np.stack([.69*np.cos(tt),.69*np.sin(tt)],axis=1))
    ax.add_patch(FancyArrowPatch(path=arc,arrowstyle="-|>",mutation_scale=17,color=fg,lw=1.5,zorder=5))
    ax.text(.12,.31,"+90°",ha="center",weight="bold",size=12)
    ax.text(-.20,-.26,"× i",color=dim,size=14,ha="center")
    label(.056,.125,"●   Scan   −Bx²",color=mint,size=12,weight="bold")
    label(.229,.125,"◆   Paper   +Bx²",color=violet,size=12,weight="bold")
    ax=fig.add_axes([.535,.24,.376,.421])
    label(.494,.696,"First-quadrant angle in the scan convention",color=dim,size=11)
    ax.set(xlim=(-.002,.104),ylim=(23.38,26.12),xticks=np.arange(0,.101,.02),yticks=[23.5,24,24.5,25,25.5,26])
    ax.yaxis.set_major_formatter(StrMethodFormatter("{x:.1f}°"))
    ax.xaxis.set_major_formatter(StrMethodFormatter("{x:.2f}"))
    ax.tick_params(length=0,pad=9)
    for border in ax.spines.values():
        border.set_visible(False)
    ax.grid(color=grid,lw=.8,alpha=.75)
    ax.set_axisbelow(True)
    ax.set_xlabel("Perturbation δ",labelpad=11)
    ax.axhline(math.degrees(t),ls="--",color=dim,lw=1.0)
    ax.text(.102,math.degrees(t)+.045,"24.489° baseline",ha="right",va="bottom",color=dim)
    d=np.linspace(0,.1,301)
    for exp,col in [(1,mint),(2,orange)]:
        ratio=(np.e+d)/(np.pi+1) if exp==1 else (np.e-d)/(np.pi+1+d)
        angles=np.degrees(np.arccos(ratio))/2
        ax.plot(d,angles,color=col,lw=2.5)
        for protocol,dx,dy in marks:
            if exp==protocol:
                ax.scatter(dx,dy,s=65,edgecolor=bg,lw=1.2,color=col,zorder=5)
        ax.text(.1035,angles[-1],f"{angles[-1]:.3f}°",va="center",size=11,color=col,weight="bold")
        ax.text(.05,angles[150]+(-.25 if exp==1 else .36), "B + δ" if exp==1 else "A + δ,  B − δ",
                color=col,size=12,weight="bold",va="center",ha="center")
    ax.scatter([0],[math.degrees(t)],s=47,color=fg,edgecolor=bg,zorder=6)
    label(.047,.038,"Right panel   /   Lines follow the exact angle equation. Colored dots show saved controls at δ = 0.01 and 0.10. All have radius 1.",size=11,color=dim)
    fig.savefig(here/"lock_angles.png",dpi=120)
    plt.close(fig)


if __name__ == "__main__":
    draw(table())
