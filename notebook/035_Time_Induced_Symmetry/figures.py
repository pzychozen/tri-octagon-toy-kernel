"""Render the two notebook figures from derived measurements and equations."""
from replay import HERE, NU, W
from continuous import rate, drive
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import cumulative_trapezoid
from matplotlib.ticker import NullLocator

bg,grid,fg,dim='#0b1522','#293f55','#f1f5fc','#b3c6d8'
teal,amber,blue,pink='#5ae0cd','#ffb46f','#9fbaff','#ff89aa'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':fg,'axes.labelcolor':dim,
                     'axes.facecolor':bg,'axes.edgecolor':grid,'figure.facecolor':bg,'xtick.color':dim,
                     'ytick.color':dim,'legend.frameon':False,'legend.fontsize':10,'lines.linewidth':2})
def axes(ax):
    ax.set_axisbelow(True)
    ax.grid(axis='y',color=grid,lw=.7)
    ax.spines[['top','right']].set_visible(False)
    ax.tick_params(length=0,pad=6)
    ax.xaxis.labelpad=9
def read(f):
    return np.genfromtxt(HERE/f,delimiter=',',names=True,dtype=None,encoding='utf8')
def header(title,subtitle):
    fig=plt.figure(figsize=(14,6.6))
    fig.text(.048,.909,title,size=22,weight='bold')
    fig.text(.048,.852,subtitle,size=12,color=dim)
    return fig

b=read('burst.csv')
r=read('refined_scan.csv')
fig=header('What happens when the two trajectories share a clock?',
           'Reconstruction of the discrete scan    /    ρ₀ = 0.618     δ = 10⁻⁶     ν = 0.08     A = 1     E₀ = 0.24476 (inferred)')
ax=fig.add_axes([.085,.211,.397,.47])
ax2=fig.add_axes([.585,.211,.37,.47])
fig.text(.048,.753,'01   A shared phase suppresses the burst',size=14,weight='bold')
fig.text(.542,.753,'02   A peak between two grid points',size=14,weight='bold')
axes(ax);axes(ax2)
ax.set(yscale='log',ylim=(.007,3700),xlim=(0,107),xlabel='Update step',ylabel='Separation / initial gap')
ax.set_yticks([.01,.1,1,10,100,1000],['0.01','0.1','1','10','100','1,000'])
ax.yaxis.set_minor_locator(NullLocator())
for col,c,title in [('gain_offset',teal,'Own phase'),('gain_shared',amber,'Shared replay'),('gain_accumulated',blue,'Accumulated phase')]:
    ax.plot(b['step'],np.where(b[col]>0,b[col],np.nan),color=c,label=title)
ax.legend(loc='upper left',borderaxespad=.45)
ax.scatter([72],[b['gain_offset'][72]],s=40,c=teal,zorder=6)
ax.text(69,1170,'1,212×',color=teal,ha='right',weight='bold',size=12)
ax.axvline(102,color=pink,ls=':',lw=1.3)
ax.text(100,1200,'Both hit 0',color=pink,ha='right')
ax.text(100,390,'step 102',color=pink,ha='right')
ax.text(5,10,'ω ≈ 0.132410',color=dim,size=10)
ax2.set(yscale='log',ylim=(1,5e5),xlim=(2.405,2.91),xlabel='Warp strength κ',ylabel='Peak gain')
ax2.set_yticks([1,10,100,1000,10000,100000],['1','10','100','1,000','10,000','100,000'])
ax2.yaxis.set_minor_locator(NullLocator())
s=r[np.isclose(r['omega'],W[5])]
ax2.plot(s['kappa'],s['gain'],c=teal,marker='.',markersize=5,lw=1.5,label='Finer grid')
ax2.scatter(s['kappa'][::16],s['gain'][::16],s=75,color=amber,edgecolor=bg,zorder=4,label='Original grid')
ax2.scatter([s['kappa'][89]],[s['gain'][89]],color=teal,s=48,zorder=6)
ax2.text(2.605,112000,'121,997×',weight='bold',color=teal,va='center',size=12)
ax2.text(2.89,2100,'ω ≈ 0.045314',color=dim,ha='right',size=10)
ax2.legend(loc='upper right',bbox_to_anchor=(1,.9))
fig.text(.048,.048,'Left    κ ≈ 4.826087. Zeros are omitted on the log scale.      Right    369 κ values. The peak precedes clipping by 87 steps.',color=dim,size=11)
fig.savefig(HERE/'phase_gain.png',dpi=120)
plt.close(fig)

m=read('modal_controls.csv')
fig=header('The center and saddle match two Reciprocal Locks views',
           'Smooth model    /    W = tanh[2(ρ − 0.618)] / tanh 2     ·     κ ≈ 4.826087     ·     ω ≈ 0.132410     ·     sampling interval = 1')
ax=fig.add_axes([.08,.207,.47,.492])
axes(ax)
fig.text(.048,.756,'01   Constant levels of H on unwrapped phase',size=14,weight='bold')
fig.text(.61,.756,'02   Local multipliers',size=14,weight='bold')
rho=np.linspace(.3,.89,710)
phase=np.linspace(-1.62,6.85,1300)
V=cumulative_trapezoid(rate(rho)/(1-rho),rho,initial=0)
V-=np.interp(m['rho'][0],rho,V)
U=NU*cumulative_trapezoid(drive(phase),phase,initial=0)
U-=np.interp(m['phase'][0],phase,U)
Z=V[:,None]-U[None,:]
ax.contour(phase,rho,Z,levels=[.005,.02,.05,.09,.12,.15,.18,.21,.26,.33,.42,.55,.72,1.0],
           linewidths=1.1,colors='#6183a5')
ax.contour(phase,rho,Z,levels=[-np.interp(m['phase'][1],phase,U)],linestyles='dashed',linewidths=1.25,colors=amber)
for i,c in enumerate((teal,amber)):
    z=m[i];x,y=z['phase'],z['rho']
    ax.scatter(x,y,s=72,color=c,edgecolors=bg,zorder=5)
    ax.text(x,y+.044,z['equilibrium'].capitalize(),color=c,ha='center',weight='bold',
            bbox=dict(boxstyle='round,pad=.2',facecolor=bg,alpha=.8,linewidth=0))
ax.axhline(m['rho'][0],color=dim,ls=':',lw=1,zorder=1)
ax.set(xlabel='Phase φ (radians)',ylabel='State ρ',ylim=(.32,.865))
for i,c in enumerate((teal,amber)):
    a=fig.add_axes([.608+i*.187,.32,.17,.35])
    q=m['q'][i]
    a.set_aspect('equal');a.axis('off')
    a.set(xlim=(-1.98,1.98),ylim=(-1.65,1.65))
    a.axvline(0,color=grid,lw=1);a.axhline(0,color=grid,lw=1)
    a.add_patch(plt.Circle((0,0),1,fill=False,color='#90a5be',lw=1.35))
    a.text(0,1.36,'Center' if i==0 else 'Saddle',ha='center',color=c,weight='bold',size=13)
    for val in np.roots([1,-2*q,1]):
        a.plot([0,val.real],[0,val.imag],color=c,lw=1.4)
        a.scatter(val.real,val.imag,edgecolor=bg,color=c,s=80,zorder=5)
    a.text(0,-1.43,'q = %.6f'%q,ha='center',color=fg,size=11)
    fig.text(.693+i*.187,.248,'B = %.6f'%m['lock_B_at_A_pi'][i],ha='center',color=c,size=12)
fig.text(.61,.174,'Reciprocal locks   /   Scan   ·   A = π   ·   δ = 0',color=dim,size=11)
fig.text(.048,.048,'The two local spectra match the squared locks. The continuous trajectories follow their own equations.',color=dim,size=11)
fig.savefig(HERE/'clock_spectra.png',dpi=120)
plt.close(fig)
