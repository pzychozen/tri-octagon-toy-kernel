"""Generate a figure from the controls in this notebook only."""
from pathlib import Path
import csv
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np
HERE=Path(__file__).resolve().parent
def read(name):
    with (HERE/name).open() as f:
        return [{k:float(v) for k,v in row.items()} for row in csv.DictReader(f)]
r=read('components.csv');s=read('split200.csv')
ink='#142d3d';grey='#495e6e';teal='#087f76';ochre='#bb5112';purple='#6c50ad'
mpl.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,
                     'axes.edgecolor':'#d5dfe3','axes.labelcolor':ink,'text.color':ink,'xtick.color':grey,'ytick.color':grey,
                     'axes.titlesize':13,'figure.facecolor':'#fafaf7','axes.facecolor':'#fafaf7'})
fig=plt.figure(figsize=(12.2,7.4))
def label(x,y,t,size=11,c=ink,bold=False,**kw):
    fig.text(x,y,t,fontsize=size,color=c,fontweight='bold' if bold else 'normal',**kw)
label(.05,.94,'TRI-OCTAGON     /     036     /     TIMING CONTROLS',10,teal,True)
label(.05,.87,'Which part of Z settles first?',23,ink,True)
label(.05,.817,'The chiral contribution settles before J in all 72 runs. The full vector norm follows the macro contribution.',12,grey)
a=fig.add_axes([.12,.21,.43,.419])
label(.05,.735,'A    One history, three readings',13,ink,True)
label(.05,.69,'300 samples    ·    8 seeds per row    ·    ε = 0.02',10,grey)
colors=[purple,teal,ochre]
for i,k in enumerate(['chiral','J','total']):
    x=[p[k] for p in r]
    y=[8-j//8+(j%8-3.5)*.079 for j in range(len(r))]
    if i==0:
        for yi,record in zip(y,r):
            a.plot([record['chiral'],record['total']],[yi,yi],color='#d9e3e6',lw=.62,zorder=0)
    a.scatter(x,y,c=colors[i],s=14,zorder=2,edgecolor='none')
for z in [2.5,5.5]:a.axhline(z,lw=1,color='#ced8df')
a.set(xlim=(0,14),ylim=(-.65,8.65),yticks=range(9),yticklabels=[f"{x['g']:.2f}      {x['k3_scale']:.1f}" for x in r[::8][::-1]],xlabel='Settling time in model units')
a.xaxis.set_label_coords(.5,-.115)
a.tick_params(axis='both',length=0,pad=7)
a.text(-.137,1.037,'g        k₃ scale',transform=a.transAxes,color=grey,fontsize=9)
a.legend(handles=[Line2D([0],[0],marker='o',color=c,ls='',label=t) for c,t in zip(colors,['½ ‖Z chiral‖','J eff','‖Z total‖'])],
         ncols=3,loc='lower center',bbox_to_anchor=(.56,.983),frameon=False,handletextpad=.1,fontsize=10,columnspacing=1.2)
a.grid(axis='x',color='#d9e3e6',alpha=.6);a.set_axisbelow(True)
label(.607,.735,'B    Same 200 samples, different order',13,ink,True)
label(.607,.69,'24 runs    ·    g = 0.10    ·    only detector settings vary',10,grey)
b=fig.add_axes([.729,.324,.226,.31])
for j,q in enumerate(s):
    x=0
    for k,col in [('J_first',teal),('ties','#dbe3e7'),('Z_first',ochre)]:
        z=q[k]
        if z:
            b.barh(3-j,z,left=x,height=.64,color=col)
            b.text(x+z/2,3-j,str(int(z)),ha='center',va='center',color=ink if k=='ties' else 'white',weight='bold',fontsize=9)
        x+=z
    assert x==24
b.set(xlim=(0,24),ylim=(-.55,3.5),xticks=[],yticks=range(4),yticklabels=[f"{q['w']:.0f}     {q['hold']:.0f}     {q['tail']:.0f}" for q in s[::-1]])
b.spines['bottom'].set_visible(False)
b.tick_params(length=0,pad=11)
label(.611,.636,'Window  Hold  Tail',9,grey)
label(.74,.636,'J first',10,teal,True);label(.813,.636,'Tie',10,grey,True);label(.865,.636,'Z first',10,ochre,True)
label(.607,.265,'One row gives two different answers',11,ink,True)
label(.607,.219,'At 30 / 7 / 50, Z wins 20 of 24 comparisons.',10,grey)
label(.607,.181,'The two J leads are large enough to make',10,grey)
label(.607,.143,'the mean delay favor J by 0.2875 time units.',10,grey)
label(.05,.047,'New local controls   •   Historical v5 detector   •   Δt = 0.05   •   The right panel uses prefixes of the same g = 0.10 runs shown at left.',9,grey)
fig.savefig(HERE/'timing.png',dpi=140)
