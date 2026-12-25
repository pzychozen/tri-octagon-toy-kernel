"""Generate the two notebook figures using only check.py's tables."""
from pathlib import Path
import numpy as np
import pandas as pd
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import LogLocator
from matplotlib.colors import LinearSegmentedColormap

here=Path(__file__).resolve().parent
def read(name):
    return pd.read_csv(here/(name+'.csv'))
ink='#142942'
grey='#445b72'
green='#007567'
rust='#b44922'
blue='#375baa'
grid='#d9e3ec'
plt.rcParams.update({'font.size':11, 'axes.spines.top':False,'axes.spines.right':False,
'axes.spines.left':False,'axes.spines.bottom':False,'text.color':ink,'xtick.color':grey,'ytick.color':grey,
'axes.labelcolor':grey,'axes.titlecolor':ink,'axes.titleweight':'bold','axes.titlepad':12,'axes.titlelocation':'left',
'axes.grid':True,'grid.color':grid,'axes.axisbelow':True,'axes.facecolor':'#f6f9fc',
'xtick.major.size':0,'ytick.major.size':0,'xtick.major.pad':7,'ytick.major.pad':7})
def head(f,title,sub):
    f.text(.067,.935,title,fontsize=19,weight='bold')
    f.text(.067,.891,sub,fontsize=11.5,color=grey)
def save(f,name):
    f.savefig(here/(name+'.png'),dpi=125)
    plt.close(f)
def ranks():
    ranks=read('mixed_020_ranks')
    t=read('time_pairs')
    f=plt.figure(figsize=(10,7.35))
    head(f,'Which measurement keeps the seed order?',
         'Same 100 runs at 45° and α = 0.20. Each point pairs two checkpoints from one seed.')
    for j,(tag,title,col) in enumerate([('E_tr','Energy',rust),('SpecPeak_tr','Spectral peak',green)]):
        ax=f.add_axes([.085+.477*j,.495,.369,.31])
        x,y=(ranks[tag+'_'+k+'_rank'] for k in ('50','100'))
        ax.plot([0,101],[0,101],ls='--',color='#8196ae',lw=1.4)
        ax.scatter(x,y,s=22,c=col,linewidths=.5,edgecolors='white')
        ax.set_title(f'{title}     {(x==y).sum()}/100 ranks unchanged',fontsize=11.6,color=col)
        ax.set_xlim(-2,103)
        ax.set_ylim(-2,103)
        ax.set_xticks([1,25,50,75,100])
        ax.set_yticks([1,25,50,75,100])
        ax.set_xlabel('Rank at t = 50')
        ax.set_ylabel('Rank at t = 100')
    ax=f.add_axes([.085,.134,.846,.214])
    ax.set_title('Exact rank matches at 45° across all eight couplings',fontsize=12)
    for offset,(key,col) in enumerate([('E_tr',rust),('SpecPeak_tr',green)]):
        h=t[t.field==key]
        x=np.arange(len(h))+.18*(2*offset-1)
        ax.bar(x,h.rank_matches,.34,color=col)
        for pos,v in zip(x,h.rank_matches):
            ax.text(pos,v+2,str(v),color=col,weight='bold',ha='center',fontsize=10)
    ax.set_xticks(np.arange(8),[f'{a:.2f}' for a in h.alpha])
    ax.set_ylim(0,118)
    ax.set_yticks([0,50,100])
    ax.grid(axis='x',visible=False)
    ax.set_xlabel('Coupling α')
    f.text(.067,.023,'The spectral peak keeps just one exact rank at α = 0.14 and 0.17. Rank matching depends on the chosen coupling.',fontsize=10,color=grey)
    save(f,'seed_order')
def gain():
    d=read('cells')
    f=plt.figure(figsize=(10,7.3))
    head(f,'Growth after the halfway checkpoint',
         'Each cell contains 100 runs. The lower chart removes a fourfold energy increase between t = 50 and 100.')
    ax=f.add_axes([.111,.64,.822,.178])
    h=d.pivot(index='deg',columns='alpha',values='runaway')
    cmap=LinearSegmentedColormap.from_list('run',['#eaf1f7',blue,'#172d50'])
    ax.grid(False)
    ax.imshow(h,aspect='auto',cmap=cmap,vmin=0,vmax=100)
    ax.set_title('Runs labelled runaway by t = 100',fontsize=12)
    ax.set_xticks(np.arange(8),[f'{v:.2f}' for v in h.columns])
    ax.set_yticks([0,1,2],['0°','45°','90°'])
    for j,k in np.ndindex(h.shape):
        v=h.iloc[j,k]
        ax.text(k,j,str(v),ha='center',va='center',color='white' if v>=50 else grey,weight='bold' if v else 'normal')
    ax=f.add_axes([.111,.149,.822,.351])
    ax.set_title('Median of E(100) / [4 E(50)]     ·     band shows the 10th to 90th percentiles',fontsize=12)
    ax.set_yscale('log')
    for degree,col,marker in [(0,rust,'o'),(45,blue,'s'),(90,green,'^')]:
        sub=d[d.deg==degree]
        x=sub.alpha.to_numpy()
        ax.fill_between(x,sub.late_q10.to_numpy(),sub.late_q90.to_numpy(),color=col,alpha=.13)
        ax.plot(x,sub.late_med,marker=marker,color=col,ms=7,label=f'{degree}°',lw=2)
    ax.set_xticks(x,[f'{v:.2f}' for v in x])
    ax.set_ylim(.36,3e10)
    ax.set_yticks([1,100,1e4,1e6,1e8,1e10])
    ax.set_xlabel('Coupling α')
    ax.legend(loc='upper left',frameon=False,ncol=3)
    f.text(.067,.031,'The upper table preserves the archive labels. The lower chart omits the invalid negative energy at 0°, α = 0.23, seed 26.',fontsize=10,color=grey)
    save(f,'late_gain')
if __name__=='__main__':
    ranks()
    gain()
