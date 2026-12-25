"""Draw a study figure from the verified tables."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
import numpy as np
import csv
from review import HERE

sky='#65c6ff'
amber='#ffb86f'
mint='#65efcf'
white='#f1f7ff'
pale='#afc5d9'
bg='#0c1622'
grid='#2b4156'
fig=plt.figure(figsize=(12,8.3),facecolor=bg)
def text(x,y,s,size=12,c=pale,bold=False,center=False):
    fig.text(x,y,s,fontsize=size,color=c,weight='bold' if bold else 'normal',
             ha='center' if center else 'left',va='center')
text(.055,.953,'044    /    CYLINDRICAL HARMONICS                                          PYRAMID     h = 0.75      ·      n = 104      ·      400 SEEDS',11,mint,True)
text(.055,.888,'The two averages hide a reversal',25,white,True)
a=fig.add_axes([.098,.513,.57,.287],facecolor=bg)
data=np.genfromtxt(HERE/'by_coupling.csv',delimiter=',',names=True)
x=data['lambda_g']
a.set_xlim(-.02,1.02)
a.set_ylim(.27,.89)
a.set_yticks([.3,.4,.5,.6,.7,.8])
a.yaxis.set_major_formatter(PercentFormatter(1))
a.set_xlabel('Pairwise coupling  λg',labelpad=6,color=pale,fontsize=11)
a.grid(axis='y',color=grid)
for s in a.spines.values():s.set_visible(False)
a.tick_params(colors=pale,labelsize=10,length=0,pad=7)
for field,c in [('position',sky),('heading',amber)]:
    a.plot(x,data[field],c=c,marker='o',lw=2,ms=5,mec=bg)
text(.062,.826,'Mean fraction of samples within 15° of a corridor',11,pale)
text(.73,.808,'AREA UNDER THE CURVE',10,pale,True)
for yy,k,v,c in [(.763,'Position','0.557841',sky),(.660,'Heading','0.557947',amber)]:
    text(.73,yy,k,12,c,True)
    text(.73,yy-.047,v,19,white)
text(.73,.556,'Mean absolute gap per seed',10,pale)
text(.73,.513,'0.062382',17,mint)

text(.055,.387,'Four target angles can describe very different arrangements',17,white,True)
text(.055,.344,'Compatible with the archived zero-coupling runs. Colored bands show the ±15° lock windows.',11,pale)
with (HERE/'compatible_targets.csv').open() as f: records=list(csv.DictReader(f))
for i,(height,n) in enumerate([(.75,84),(.75,104),(.90,84),(.90,104)]):
    matches=[r for r in records if float(r['height'])==height and int(r['n'])==n]
    assert len(matches)==4 and len({r['peaks_deg'] for r in matches})==1
    theta=np.deg2rad([float(x) for x in matches[0]['peaks_deg'].split()])
    coverage=float(matches[0]['uniform_coverage'])
    cx=.15+i*.232
    a=fig.add_axes([cx-.062,.127,.124,.179],projection='polar',facecolor=bg)
    a.set_ylim(0,1.13)
    a.set_axis_off()
    u=np.linspace(0,2*np.pi,721)
    a.plot(u,np.ones(len(u))*.89,c=grid,lw=8)
    for t in np.arange(4)*np.pi/2:a.plot([t,t],[0,1.05],c=grid,lw=.9)
    for t in theta:
        a.plot(t+np.linspace(-np.pi/12,np.pi/12,60),np.full(60,.89),lw=8,color=mint,solid_capstyle='butt')
    for t in theta:
        a.plot([t,t],[.5,.89],color=white,lw=1.25)
        a.plot([t],[.89],'o',ms=5,mfc=white,mec=bg)
    text(cx,.091,f'h = {height:.2f}   ·   n = {n}',11,white,True,True)
    text(cx,.052,f'{coverage:.1%} of the circle',10,mint,False,True)
fig.savefig(HERE/'lock.png',dpi=126,facecolor=bg)
