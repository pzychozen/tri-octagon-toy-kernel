"""Plot the recorded reset window and labelled angular comparison."""
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from matplotlib.patches import Circle
root=Path(__file__).resolve().parent
a=pd.read_csv(root/'targets.csv')
a=a[a.reset_group=='switched'].set_index('sector').loc[['even','odd','all']]
p=pd.read_csv(root/'transition.csv')
p=p[(p.step>=765)&(p.step<=776)]
bg='#0b1420'; card='#101f2e'; t='#e7f2ff'; muted='#a6bed2'; gold='#ffb46e'; mint='#67e3cb'; grid='#2b4053'; pink='#f98da6'
plt.rcParams.update({'font.size':11,'font.family':'DejaVu Sans','text.color':t,'axes.facecolor':card,'axes.edgecolor':grid,'xtick.color':muted,'ytick.color':muted})
fig=plt.figure(figsize=(12,7.3),facecolor=bg)
def txt(x,y,msg,size=11,color=t,weight='normal',**kw):
    fig.text(x,y,msg,fontsize=size,color=color,weight=weight,va='center',**kw)
txt(.045,.948,'Which direction did each body receive?',22,t,'bold')
txt(.045,.892,'Tri-Octagon   /   Three-body probe     •     Seed 1234     •     371 resets under gravity     •     3 bodies per reset',11,muted)
txt(.045,.812,'Odd sector   ·   q = 1',13,t,'bold')
ax=fig.add_axes([.043,.428,.275,.347],aspect='equal')
ax.set(xlim=(-1.29,1.29),ylim=(-1.2,1.2));ax.axis('off')
ax.add_patch(Circle((0,0),1,fc=card,ec=grid))
for k in range(12):
    x,y=np.cos(k*np.pi/6),np.sin(k*np.pi/6)
    if k%2==0:
        ax.plot([0,x],[0,y],color=gold,lw=1.7,ls=(0,(3,3)))
        ax.scatter(x,y,s=24,color=gold)
    if k%4==1:
        ax.annotate('',xy=(x,y),xytext=(0,0),arrowprops=dict(arrowstyle='-|>',lw=2.7,color=mint,shrinkB=0,mutation_scale=15))
        ax.text(1.15*x,1.12*y,str(k*30)+'°',ha='center',va='center',color=mint,weight='bold')
ax.scatter(0,0,s=35,color=t,zorder=5)
txt(.045,.389,'Three exact resets. Zero six-ray hits.',10.5,muted)
txt(.364,.812,'Within 10° after the gravity step and wall check',13,t,'bold')
txt(.366,.765,'●  Fixed six rays',10.5,gold,'bold')
txt(.548,.765,'●  Assigned planar direction',10.5,mint,'bold')
ax=fig.add_axes([.492,.413,.458,.317])
ys=np.array([2,1,0])
ax.set(xlim=(0,76),ylim=(-.53,2.53))
ax.set_yticks(ys,[f'{label}   ({n:,})' for label,n in zip(['Even q','Odd q','All'],a.rows)])
ax.set_xticks([0,20,40,60],['0%','20%','40%','60%'])
ax.tick_params(length=0,pad=7)
ax.set_axisbelow(True);ax.grid(axis='x',color=grid);ax.spines[:].set_visible(False)
for k,offset,col in [('six_ray',.18,gold),('assigned',-.18,mint)]:
    v=a[k]/a.rows*100
    ax.barh(ys+offset,v,height=.238,color=col)
    for y,num in zip(ys+offset,v):ax.text(num+1.4,y,f'{num:.1f}%',color=col,va='center',weight='bold',fontsize=10)
txt(.045,.306,'The last reset and the first box violation',13,t,'bold')
txt(.95,.305,'Recorded steps 765–776',10,muted,ha='right')
ax=fig.add_axes([.211,.105,.745,.161])
ax.set(xlim=(764.5,776.5),ylim=(-.45,2.45))
ax.set_yticks([2,1,0],['Turn test available','Velocity reset','All bodies in box'])
ax.set_xticks(p.step)
ax.tick_params(length=0,pad=6,labelsize=10);ax.spines[:].set_visible(False)
for y,cond in [(2,p.gate_open),(1,p.event),(0,p.switched_extent<=1)]:
    for i,active in zip(p.step,cond):
        color=mint if active else pink if y==0 else grid
        ax.barh(y,.95,height=.82,left=i-.475,color=color)
        ax.text(i,y,'yes' if active else 'no',ha='center',va='center',fontsize=9,color=bg if color!=grid else muted)
txt(.045,.031,'All resets occur at steps 1–770. Only steps 771 and 772 remain before the first boundary failure at 773.',10,muted)
fig.savefig(root/'probe.png',dpi=125,facecolor=bg)
plt.close(fig)

archive=root.parents[2]/'kernel_TO'/'outputs'/'threebody_probe'/'20260130_155315_b755fe2a'
v=pd.read_csv(archive/'seed_world.csv',nrows=2310)
tri=pd.read_csv(root/'triangle_gravity.csv').set_index('step')
fig=plt.figure(figsize=(12,7.1),facecolor=bg)
txt(.045,.946,'How much of the triangle survives one step?',22,t,'bold')
txt(.045,.886,'A 30° turn gives four orientations. Two turns invert the triangle. Four turns restore it with the bodies relabelled.',11,muted)
def wheel(cx,cy,r,phase,actual=None):
    ax=fig.add_axes([cx-r,cy-r*12/7.1,2*r,2*r*12/7.1],aspect='equal')
    ax.axis('off');ax.set(xlim=(-1.08,1.08),ylim=(-1.08,1.08))
    ax.add_patch(Circle((0,0),1,edgecolor='#3c566d',facecolor=card))
    for k in range(12):
        ang=k*np.pi/6
        ax.plot(np.cos(ang)*np.array([.86,1]),np.sin(ang)*np.array([.86,1]),lw=1,c='#56718a')
    u=np.exp(1j*np.radians(30*phase+np.arange(4)*120))
    ax.fill(u.real,u.imag,color=gold,alpha=.08)
    ax.plot(u.real,u.imag,'o-',lw=1.6,color=gold,ms=5)
    if actual is not None:
        for c in np.exp(1j*actual):
            ax.annotate('',xy=(c.real,c.imag),xytext=(0,0),arrowprops=dict(arrowstyle='-|>',lw=2.2,color=mint,shrinkB=0,mutation_scale=14))
        ax.scatter([0],[0],color=mint,s=16)
for j,label in enumerate(['1','i','−1','−i']):
    x=.15+.232*j
    wheel(x,.706,.083,j)
    txt(x,.532,f'q mod 4 = {j}     •     H₃ = {label}',11,gold,'bold',ha='center')
txt(.045,.449,'Two resets under gravity',14,t,'bold')
txt(.552,.449,'●  Assigned directions',10.5,gold,'bold')
txt(.763,.449,'→  Recorded headings',10.5,mint,'bold')
for j,step in enumerate([402,770]):
    sample=tri.loc[step];x=.143+j*.461
    wheel(x,.266,.102,2,v.loc[v.step==step,'vxy_angle'].to_numpy())
    txt(x+.115,.36,f'Step {step}',14,t,'bold')
    txt(x+.115,.302,'Orientation 2 recovered',11,mint,'bold')
    txt(x+.115,.251,f'|H₃| = {sample.magnitude:.3f}',11,muted)
    txt(x+.115,.20,f'Worst error  {sample.max_error_best_permutation_deg:.1f}°',11,t)
    txt(x+.115,.15,'All three within 10°' if sample.max_error_best_permutation_deg<=10 else 'Three-way match fails',10.5,muted)
txt(.045,.056,f'Of {len(tri)} resets, {tri.match.sum()} gave the expected orientation. Only {(tri.max_error_best_permutation_deg<=10).sum()} put every heading within 10° of a distinct assigned direction.',11,t)
fig.savefig(root/'triangles.png',dpi=125,facecolor=bg)
