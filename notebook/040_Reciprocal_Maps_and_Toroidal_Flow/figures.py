"""Figures for notebook 040 using local study tables, without rerunning the kernel."""
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from matplotlib.lines import Line2D

root=Path(__file__).resolve().parent
def read(name):return np.genfromtxt(root/name,delimiter=',',names=True)
ink='#132740'
mid='#435d79'
muted='#d4e0ec'
green='#007f78'
orange='#b74b1f'
purple='#6254ac'
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'axes.spines.top':False,'axes.spines.right':False,
    'axes.spines.left':False,'axes.spines.bottom':False,'xtick.major.size':0,'ytick.major.size':0,
    'text.color':ink,'axes.labelcolor':mid,'xtick.color':mid,'ytick.color':mid,'axes.labelpad':8,
    'axes.titlelocation':'left','axes.titleweight':'bold','axes.titlepad':12,'axes.titlesize':13})
def start(title,subtitle):
    fig=plt.figure(figsize=(13.4,6.5),facecolor='#f8fafc')
    fig.text(.052,.922,title,fontsize=21,weight='bold')
    fig.text(.053,.863,subtitle,fontsize=12.2,color=mid)
    return fig

def axes(fig,rect,title):
    a=fig.add_axes(rect,facecolor='none')
    a.set_title(title)
    a.set_axisbelow(True)
    a.grid(axis='y',lw=.75,color=muted)
    return a

def save(fig,name,desc):
    fig.text(.052,.042,desc,color=mid,fontsize=10.2)
    fig.savefig(root/name,dpi=144)
    plt.close(fig)

def bearings():
    s=read('seed24_bearings.csv')[-18:]
    all=read('bearing_study.csv')
    fig=start('A half-turn can disappear from a clock reading',
         'Same projected direction, measured three ways   /   Real channel triple viewed along (1, 1, 1)   /   g = 0.6668')
    ax=axes(fig,[.088,.221,.446,.47],'Seed 24   ·   final 18 recorded directions')
    for m,col in [(1,mid),(3,orange),(12,green)]:
        ax.plot(s['step'],s['real_m'+str(m)+'_cos'],lw=1.65,color=col,marker='o',ms=4,label='cos θ' if m==1 else f'cos {m}θ')
    ax.set(ylim=(-1.07,1.07),yticks=[-1,-.5,0,.5,1],xticks=np.arange(1982,2000,3),xlabel='Recorded sample',ylabel='Cosine reading')
    ax.legend(frameon=False,loc='lower left',bbox_to_anchor=(-.029,1.152),ncol=3,fontsize=10,handlelength=1.8)
    ax=axes(fig,[.645,.221,.298,.47],'121 runs   ·   final 100 updates')
    for j,(m,col) in enumerate([(3,orange),(6,purple),(12,green)]):
        vals=all['real_m'+str(m)]
        ax.scatter(np.sort(vals),j+np.random.default_rng(40).uniform(-.15,.15,len(vals)),s=12,c=col,alpha=.41,lw=0)
        med=np.median(vals)
        ax.plot(med,j,'D',ms=9,markerfacecolor=col,markeredgecolor=ink)
        ax.text(med,j-.28,f'{med:.6f}',color=col,weight='bold',ha='center')
    ax.set_xscale('log')
    ax.set(ylim=(2.52,-.52),xlim=(.00006,2.95),yticks=[0,1,2],yticklabels=['m = 3','m = 6','m = 12'],
           xticks=[.0001,.001,.01,.1,1],xticklabels=['0.0001','0.001','0.01','0.1','1'],xlabel='One-step change in the phase marker   ·   log scale')
    ax.grid(axis='x',color=muted,linewidth=.7)
    ax.tick_params(which='minor',length=0)
    ax.text(0,1.20,'Each dot is a run median. Diamonds mark the median across runs.',transform=ax.transAxes,fontsize=9.3,color=mid)
    save(fig,'bearings.png','The phase marker retains both sine and cosine. Its change is half the chord distance on a unit circle, from 0 (unchanged) to 1 (reversed).')
def clocks():
    a=read('transport_scan.csv')
    fig=start('The stopping time changes the survival result',
        'Scalar collapse model   /   18 speeds × 30 starting states   /   η = 0.95, A = 0.01, p = 12/π')
    ax=axes(fig,[.098,.213,.49,.508],'Time to divergence by phase speed')
    ax.axhline(20,color=orange,ls='--',lw=1.5,zorder=1)
    ax.scatter(a['gamma'],a['T'],s=15,color=green,alpha=.52,lw=0)
    r=a[np.argmin(a['T'])]
    ax.scatter(r['gamma'],r['T'],s=43,color=orange)
    ax.annotate(f"Trial 29    T* = {r['T']:.4f}",(r['gamma'],r['T']),xytext=(.028,16.7),color=orange,
                arrowprops={'arrowstyle':'-','color':orange})
    ax.text(20,20.75,'Cutoff at 20',color=orange,ha='right',fontsize=10)
    ax.set_xscale('log')
    ax.set(ylim=(15,56),xlim=(.006,42),xlabel='Phase speed coefficient γ',ylabel='Divergence time T*')
    ax.tick_params(which='minor',length=0)
    ax=axes(fig,[.688,.213,.257,.508],'Fraction still finite')
    x=np.sort(a['T'])
    ax.step(np.r_[0,x,60],np.r_[1,1-np.arange(1,len(x)+1)/len(x),0],where='post',color=purple,lw=2.3)
    ax.axvline(20,color=orange,ls='--',lw=1.4)
    ax.yaxis.set_major_formatter(PercentFormatter(1))
    ax.set(xlim=(0,60),ylim=(-.025,1.08),xlabel='Observation time',yticks=np.arange(5)*.25)
    ax.scatter([20],[(x>20).mean()],c=orange,zorder=3,s=35)
    ax.text(2,.855,'539/540\nat t = 20',weight='bold',color=orange,fontsize=10)
    ax.text(56,.175,'0/540\nat t = 60',ha='right',color=purple,weight='bold',fontsize=10)
    save(fig,'times.png','The grid follows the supplied JSX. Times come from integration in unwrapped phase. The experiment concerns the scalar ODE only.')
if __name__=='__main__':
    bearings()
    clocks()
