"""Plots and cross-file checks for Research 042. Run after the five experiments."""
import csv
import hashlib
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
import numpy as np
from baseline import ROOT

def rows(name):
    with (ROOT / (name+".csv")).open(encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))

for r in rows("sources"):
    assert hashlib.sha256((ROOT/"originals"/r["name"]).read_bytes()).hexdigest()==r["sha256"]
for name, count in (("sweep_unique",88),("sweep_slots",102)):
    assert sum(r["regime"]=="STABLE" for r in rows(name))==count
assert all(r["origin"]==r["n"] and (r["trial"]=="open" or float(r["score"])==.5)
           for r in rows("pair_scores"))
keys = ["donor","receiver","timing","bit","lag"]
def key(r):
    return tuple(int(r[k]) for k in keys)

fresh = {key(r):r for r in rows("disconnected_trials")}
assert len(fresh)==96*8
clock = rows("clock_trials")
assert len(clock)==4*len(fresh)
for r in clock:
    s = fresh[key(r)]
    assert s["origin"]==s["receiver"]
    assert abs(float(s["paired_mem"])-float(r["mem"])-float(r["ref_error"]))<1e-15
chosen = [r for r in clock if r["age"]=="4"]
assert len(chosen)==len(fresh)
assert all(float(r["mem"])*int(r["bit"])>1.e-9 for r in chosen if r["lag"]=="256")
assert all(abs(float(r["mem"]))<1.e-9 for r in chosen if r["lag"]=="512")
print("Original hashes, scan counts, controls, receiver identities and paired clock rows verified.")

BG="#f6f8fb"
INK="#132842"
GRAY="#49637b"
GRID="#dce4ed"
GREEN="#007566"
BLUE="#315cb2"
RED="#b04421"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":11,"axes.spines.top":False,
     "axes.spines.right":False,"axes.spines.left":False,"axes.spines.bottom":False,
     "axes.labelcolor":GRAY,"text.color":INK,"xtick.color":GRAY,"ytick.color":GRAY,
     "axes.facecolor":BG,"figure.facecolor":BG,"xtick.major.size":0,"ytick.major.size":0})
def new(title,sub):
    f = plt.figure(figsize=(12.4,6.3))
    f.text(.043,.935,"TRIOCTA LAB    /    042      +      PORTAL GEOMETRY",color=GREEN,size=10,weight="bold")
    f.text(.043,.852,title,size=22,weight="bold")
    f.text(.044,.795,sub,size=12,color=GRAY)
    return f

def finish(fig,name):
    fig.savefig(ROOT/(name+".png"),dpi=145,facecolor=BG)
    plt.close(fig)

fig = new("A small turn can reach B. A large reflection can disappear.",
          "Both changes preserve A’s amplitudes. Only one changes the signed product that drives its shell.")
ax=fig.add_axes([.04,.255,.39,.42])
ax.set_aspect("equal")
theta=(np.pi-float(rows("reflection")[0]["initial_angle_delta"]))/2
a=np.linspace(0,np.pi,401)
ax.plot(np.cos(a),np.sin(a),color="#acbdce",lw=2)
ax.plot([-1.11,1.11],[0,0],color=GRAY,lw=1)
ax.plot([0,0],[-.02,1.1],color="#acbdce",lw=1)
ax.plot([-np.cos(theta),np.cos(theta)],[np.sin(theta)]*2,"--",lw=1.6,c=GREEN)
for t,c in [(theta,GREEN),(np.pi-theta,GREEN),(theta+.05,RED)]:
    ax.plot([0,np.cos(t)],[0,np.sin(t)],color=c,lw=1.2)
    ax.scatter(np.cos(t),np.sin(t),s=42,zorder=3,edgecolor=BG,color=c)
ax.text(0,.27,"Equal $J_{eff}$",ha="center",weight="bold",color=GREEN)
ax.text(-1,-.12,"Reflected",ha="center",color=GREEN,weight="bold")
ax.text(1,-.12,"Original",ha="center",color=GREEN,weight="bold")
ax.annotate("+2.86°",xy=(np.cos(theta+.05),np.sin(theta+.05)),xytext=(1.10,.60),
    ha="center",color=RED,weight="bold",arrowprops=dict(arrowstyle="-",lw=1.3,color=RED))
ax.set_xlim(-1.32,1.32)
ax.set_ylim(-.24,1.12)
ax.axis("off")
fig.text(.045,.693,"A’s common phase",weight="bold",size=14)
fig.text(.045,.201,"For the aligned triad, the signed product is",color=GRAY)
fig.text(.045,.155,r"$J_{\rm eff}=r_0 r_1 r_2 \sin\theta$.",size=14)
ax=fig.add_axes([.51,.238,.445,.402])
fig.text(.51,.693,"Change in B’s amplitude",weight="bold",size=14)
p=[r for r in rows("receiver_trace") if r["test"]=="phase+" and int(r["tick"])<=64]
xx=np.arange(65)
yy=np.array([0]+[float(r["k"])*1e6 for r in p])
ax.set_axisbelow(True)
ax.grid(axis="y",color=GRID,lw=1)
ax.plot(xx,yy,color=RED,lw=2.5)
ax.plot(xx,np.zeros_like(xx),color=GREEN,lw=2.5)
ax.scatter([64,64],[yy[-1],0],s=48,color=[RED,GREEN],zorder=5)
ax.text(62,.034,"161° reflection",color=GREEN,ha="right",weight="bold")
ax.text(62,-.45,"2.86° turn",color=RED,ha="right",weight="bold")
ax.set_xlim(0,66)
ax.set_ylim(-.75,.12)
ax.set_yticks([0,-.2,-.4,-.6])
ax.set_xticks([0,16,32,48,64])
ax.set_xlabel("Ticks after changing A",labelpad=7)
ax.set_ylabel("Δκ of B  (× 10⁻⁶)",labelpad=7)
fig.text(.044,.06,"Historical model   /   Settled default pair   /   Changes measured against the same pair with A left alone.",size=10.4,color=GRAY)
finish(fig,"reflection")

fig = new("What remains 256 ticks after disconnection?",
          "96 trials   /   12 fresh pairs × 4 start times × 2 turns   /   Both incoming terms set to zero after tick 64")
fig.text(.045,.694,"Signed memory change in B",size=14,weight="bold")
fig.text(.045,.644,"Compared with a saved copy of B run in isolation",color=GRAY,size=10.5)
ax = fig.add_axes([.089,.239,.423,.356])
x=np.array([0,4,16,32,64,128,256,512])
ax.axhspan(-1,1,color="#d8e1eb")
ax.axhline(0,lw=.85,color="#8396aa")
for bit,c,lab in [(1,GREEN,"+0.025 rad"),(-1,BLUE,"−0.025 rad")]:
    y=np.array([[float(r["mem"])*1e9 for r in chosen if int(r["lag"])==t and int(r["bit"])==bit] for t in x])
    ax.fill_between(x,y.min(axis=1),y.max(axis=1),color=c,alpha=.16,lw=0)
    ax.plot(x,np.median(y,axis=1),color=c,lw=2.1,marker="o",ms=4.5,label=lab)
ax.set_xlim(-5,525)
ax.set_xticks([0,64,128,256,384,512])
ax.set_ylim(-32,32)
ax.set_yticks([-30,-15,0,15,30])
ax.set_ylabel("Δ z_mem  (× 10⁻⁹)",labelpad=5)
ax.set_xlabel("Ticks after disconnection",labelpad=8)
ax.legend(frameon=False,loc="upper right",fontsize=10.5)
ax.grid(axis="y",lw=.6,c=GRID)
ax.set_axisbelow(True)
fig.text(.565,.694,"Which direction did A turn?",size=14,weight="bold")
fig.text(.565,.644,"Correct signs out of 96, by reference and delay",size=10.5,color=GRAY)
grid=fig.add_axes([.565,.218,.404,.384])
grid.axis("off")
for j,t in enumerate([0,64,256,512]):
    grid.text(.425+j*.16,.92,str(t),size=11,ha="center",color=GRAY,weight="bold")
for i,(lab,table,field) in enumerate([("B before turn",list(fresh.values()),"own_mem"),
        ("B run alone",chosen,"mem"),("No-turn twin",list(fresh.values()),"paired_mem")]):
    y=.733-i*.228
    grid.text(0,y,lab,va="center",fontsize=11.5)
    for j,t in enumerate([0,64,256,512]):
        m=np.array([float(r[field])*int(r["bit"]) for r in table if int(r["lag"])==t])
        assert len(m)==96
        correct=int(np.sum(m>1e-9))
        unresolved=int(np.sum(abs(m)<=1.e-9))
        assert unresolved in (0,96) and correct in (0,48,96)
        txt="—" if unresolved else str(correct)
        col=GRID if unresolved else (GREEN if correct==96 else "#ffd9b2")
        grid.add_patch(Rectangle((.353+j*.16,y-.1),.146,.201,color=col))
        grid.text(.426+j*.16,y,txt,ha="center",va="center",weight="bold",size=13,color="white" if correct==96 else INK)
grid.text(0,.036,"48 = chance level       — = all below threshold",color=GRAY,size=10.2)
fig.text(.045,.081,"Bands span all 48 trials per direction. The gray strip marks the ±10⁻⁹ threshold. A saved copy uses B’s state four ticks before the turn.",color=GRAY,size=10)
fig.text(.045,.043,"B’s own phase identified its original preparation in every trial. These are deterministic simulations without added noise.",color=GRAY,size=10)
finish(fig,"retention")
