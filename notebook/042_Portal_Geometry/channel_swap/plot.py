"""Plot the median turn-signed paired traces from the 50-digit replay."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

here = Path(__file__).resolve().parent
data = [np.genfromtxt(here/(name+'_medians.csv'),delimiter=',',names=True)
        for name in ('original','fresh')]
ink,muted,green,plum,grid,bg = '#172e46','#49637c','#007466','#994672','#dce4ed','#f7f9fc'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':ink,
    'xtick.color':muted,'ytick.color':muted,'axes.facecolor':bg,'figure.facecolor':bg,
    'axes.labelcolor':muted,'xtick.major.size':0,'ytick.major.size':0})
fig = plt.figure(figsize=(12.3,5.6))
fig.text(.045,.924,'TRIOCTA LAB    /    RESEARCH 042     •     CHANNELS 0 AND 2',size=10,weight='bold',color=green)
fig.text(.045,.825,'Same starting J, different memory after one tick',size=21,weight='bold')
fig.text(.045,.757,'Each trace subtracts its own unturned twin. Values are medians after multiplying by the sign of A’s turn.',color=muted)
for x,title in [(.045,'A   Signed ΔJ  (× 10⁻¹¹)'),(.525,'B   Signed Δ memory  (× 10⁻¹²)')]:
    fig.text(x,.645,title,size=13,weight='bold')
for i,(key,scale,ticks,ylim) in enumerate([('J',1e11,[0,1,4,8,12,16,20,24],(-2.1,.08)),
                                        ('memory',1e12,[0,23,64,128,192,256],(-1.14,.05))]):
    a=fig.add_axes([.092+i*.48,.236,.368,.355])
    a.spines[:].set_visible(False)
    a.set_axisbelow(True)
    a.grid(color=grid,lw=.75)
    a.axhline(0,lw=.8,c=muted)
    stop=ticks[-1]+1
    marks=([0,1,2,4,8,12,16,20,24] if i==0 else [0,10,23,40,64,96,128,160,192,224,256])
    for name,c in [('normal',green),('swapped',plum)]:
        values= name+'_'+key
        a.plot(np.arange(stop),data[0][values][:stop]*scale,color=c,lw=2.5)
        a.scatter(marks,data[1][values][marks]*scale,s=24,facecolor=bg,edgecolor=c,zorder=5,lw=1.25)
    a.set_xticks(ticks)
    a.set_xlim(-.01*stop,stop-1+.01*stop)
    a.set_ylim(*ylim)
    a.set_yticks([-2,-1.5,-1,-.5,0] if i==0 else [-1,-.75,-.5,-.25,0])
    a.set_xlabel('Free ticks since disconnection',labelpad=6)
    if i==1:
        a.annotate('5.02× at tick 23',xy=(23,-1.026),xytext=(89,-1.02),color=plum,weight='bold',
                   arrowprops={'arrowstyle':'->','color':plum,'lw':1.2})
fig.text(.045,.052,'—  Original order',weight='bold',color=green)
fig.text(.243,.052,'—  Swapped',weight='bold',color=plum)
fig.text(.414,.052,'Lines show 96 original cases. Circles show 96 fresh cases.',color=muted)
fig.savefig(here/'paired.png',dpi=135)
