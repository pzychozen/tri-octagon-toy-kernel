"""Regenerate the notebook figure from saved observations. No new trajectory."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from compare import HERE, RUN, XYZ, wavelength, display_rgb, a, q1, q2

def vector(index):
    with np.load(RUN/'history.npz',allow_pickle=False) as h:
        x=h['Omega'][index]
    return x/np.linalg.norm(x)

def kernel():
    # Integral of exp(-i d 550/lambda) weighted by the three color functions and source.
    d=np.arange(2001)/100
    return np.exp(-1j*d[:,None]*(550/wavelength))@XYZ

def image_grid(x, k):
    xx,yy=np.meshgrid(np.linspace(-2.6,2.6,781),np.linspace(-1.75,1.75,525))
    phase=xx[:,:,None]*(a@q1)+yy[:,:,None]*(a@q2)
    out=np.broadcast_to(XYZ.sum(axis=0),phase.shape).copy()
    for i,j in [(0,1),(1,2),(2,0)]:
        d=phase[:,:,i]-phase[:,:,j]
        z=x[i]*x[j].conjugate()
        s=np.abs(d)*100
        u=s.astype(int)
        interp=k[u]+(k[u+1]-k[u])*(s-u)[:,:,None]
        out+=2*(z.real*interp.real-z.imag*np.sign(d[:,:,None])*interp.imag)
    return out/3

def figure():
    data=np.genfromtxt(HERE/'tetra_observations.csv',names=True,delimiter=',')
    gap=np.abs(data['Y_lum_A']-data['Y_lum_B'])
    n=int(gap.argmax())
    x=vector(n)
    im=image_grid(x,kernel())
    # Independently compare the marked point in both fields with direct integration.
    for i,sign in enumerate((1,-1)):
        h=np.exp(-sign*1j*(a@q1)[:,None]*(550/wavelength))
        np.testing.assert_allclose(im[262,390+sign*150], (abs(x@h)**2/3)@XYZ,atol=2e-5)
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'text.color':'#152b39',
                         'axes.labelcolor':'#526878','xtick.color':'#526878','ytick.color':'#526878'})
    fig=plt.figure(figsize=(11,8.1),facecolor='#fafbf9')
    fig.text(.06,.948,'029    /    TRI-OCTAGON     •     OPTICAL OBSERVATION',weight='bold',color='#086b65',size=10)
    fig.text(.06,.883,'One triad viewed through two inverted faces',size=22,weight='bold')
    fig.text(.06,.839,f'Seed 24     g = 0.6625     ε = 0.003     λ phase = 0     •     Sample {n} at t = {data["t"][n]:.2f}     •     Largest Y difference in this run',size=11)
    for j,(name,frame) in enumerate([('A',im),('B',im[::-1,::-1])]):
        start=.06+.46*j
        ax=fig.add_axes([start,.397,.425,.39])
        ax.imshow(display_rgb(frame),origin='lower',extent=(-2.6,2.6,-1.75,1.75),aspect='auto')
        for width,c in [(3,'#192633'),(1.4,'white')]:
            ax.add_patch(Circle((1,0),.081,fill=False,linewidth=width,color=c))
        ax.set_axis_off()
        fig.text(start,.362,'Face '+name,weight='bold',size=12)
        fig.text(start+.425,.362,f'Marked point   Y = {data["Y_lum_"+name][n]:.4f}',ha='right',size=11)
    fig.text(.06,.311,'Absolute difference in relative luminance at the marked point',weight='bold',size=11)
    ax=fig.add_axes([.102,.15,.842,.133],facecolor='none')
    ax.plot(np.arange(1,5001),gap,color='#077f77',lw=1.35)
    ax.scatter([n+1],gap[n],color='#b84c28',s=22,zorder=4)
    ax.set_xscale('log')
    ax.set(xlim=(1,5000),ylim=(-.005,.133),yticks=[0,.05,.10],xticks=[1,3,8,21,51,101,501,1001,5000])
    ax.set_xticklabels(['0','2','7','20','50','100','500','1000','4999'])
    ax.set_xlabel('Sample index  ·  log spacing in index + 1',labelpad=4)
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0,pad=4)
    ax.grid(axis='y',color='#d7e0e1',linewidth=.7)
    ax.set_axisbelow(True)
    fig.text(.06,.048,'Simulated three-point interference   /   5800 K source   /   CIE 1931 2° observer   /   common display exposure',size=9.5)
    fig.text(.06,.022,'Color data  ·  CIE (2019), DOI 10.25039/CIE.DS.xvudnb9b, CC BY-SA 4.0. The two fields use the same detector coordinates.',size=8.6,color='#526878')
    fig.savefig(HERE/'Dual_faces.png',dpi=145)
    plt.close(fig)

if __name__=='__main__':
    figure()
