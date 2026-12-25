"""Compare with unmodified 042 and reconstruct three writes at high precision."""
from model import *
import sys
sys.path.insert(0,str(DIR.parent))
from originals import portal_geometry as pg
import math, mpmath as mp
npz=np.load('prepared.npz')
# Verify scalar 042 including burn-in, one-way inputs and free ticks.
p=pg.PortalSystem()
max_err=0
for j in [260,391,462,697]:
    x=load('A','H').take([j]);y=load('B','H').take([j])
    def compare(s,q):
        global max_err
        assert s.phi_index==int(q.c[0])
        max_err=max(max_err,max(abs(s.Omega-q.x[0])),abs(s.z_mem-q.m[0]),abs(s.shell_h-q.h[0]),abs(s.shell_vel-q.v[0]))
    def original(k):
        a=pg.GeoState(Omega=(INIT if k==0 else INIT.conj())*np.exp(1j*npz['offsets'][k,j]),phi_index=int(npz['ab'[k]][j]))
        for _ in range(500):p.engine_A.step(a)
        a.shell_h=pg.LN_PHI/2;a.shell_vel=0.
        for _ in range(3000):p.engine_A.step(a,shell_force=-.3*(a.shell_h-pg.LN_PHI))
        return a
    a=original(0);b=original(1)
    compare(a,x);compare(b,y)
    x.x*=np.exp(.025j);a.Omega*=np.exp(.025j)
    for k in range(7):
        f=inputs(y,donor(x))
        pa=p.portal_proximity(a);pb=p.portal_proximity(b)
        p.engine_B.step(b,amp_mod=.03*pa*pb*(a.rho-.5),shell_force=-(.3+.1*pa)*(b.shell_h-pg.LN_PHI))
        p.engine_A.step(a,shell_force=-.3*(a.shell_h-pg.LN_PHI))
        free(y,f[:,0],f[:,1]);free(x)
        compare(a,x);compare(b,y)
    for _ in range(256):
        p.engine_B.step(b,shell_force=-.3*(b.shell_h-pg.LN_PHI))
        free(y)
        compare(b,y)
assert max_err<1e-12
print('042 max error',max_err,flush=True)
mp.mp.dps=55
M=mp.mpf
T=mp.log((1+mp.sqrt(5))/2)
r=(mp.sqrt(5)-1)/2
eps=M('.05')
ks=[1,M('1.08'),M('1.24')]
def starting(side,mode,j):
    q=load(side,mode)
    return ([mp.mpc(v) for v in q.x[j]],M(q.h[j]),M(q.v[j]),M(q.m[j]),int(q.c[j]))
def sat(x):return x/(1+abs(x))
def density(x):return sat(mp.sqrt(sum(abs(z)**2 for z in x)))
def advance(state,mode,src=None):
    x,h,v,m,c=state
    if src:
        p=mp.exp(-2*(src[1]-T)**2)
        d=M('.03')*p*mp.exp(-2*(h-T)**2)*(density(src[0])-M('.5'))
    else:p=d=0
    u=sum(z/abs(z) for z in x)
    direction=u/abs(u)
    a=sum(x)
    y=[z+eps*z*(k*(1+d)-abs(z)**2)+M('.2')*(a-3*z)+M('.001')*(abs(z)*direction-z) for k,z in zip(ks,x)]
    c=(c+1)%12
    g=sat((y[0]*y[1].conjugate()*y[2]).imag)
    if mode=='H':m=M('.99')*m+M('.01')*g
    z=r*density(y)*mp.cos(3*(mp.pi*c/6-M('.244')))+(g if mode=='I' else m)
    v=M('.8')*v+eps*z-(M('.30')+M('.1')*p)*(h-T)
    return y,h+v,v,m,c
def precise(j,mode,msg,angle,stop):
    out=[]
    for sign in [-1,1]:
        a=starting('A',mode,j);b=starting('B','Z',j)
        mul=mp.expj(sign*M('.025')) if msg=='phase' else 1+sign*M('.01')
        a=([mul*z for z in a[0]],*a[1:])
        b=([z*mp.expj(M(str(angle))*i) for z,i in zip(b[0],(1,0,-1))],*b[1:])
        for _ in range(7):b,a=advance(b,'Z',a),advance(a,mode)
        del a
        keep=[]
        for k in range(stop+1):
            if k in (0,60,256,1024,4096):
                keep.append((k,mp.arg(sum(b[0])),mp.sqrt(sum(abs(z)**2 for z in b[0])),b[1],mp.arg(b[0][2]/b[0][0])))
            if k<stop:b=advance(b,'Z')
        out.append(keep)
    return [[v[0],*(p-q for p,q in zip(v[1:],u[1:]))] for u,v in zip(*out)]
rows=[]
for mode,msg in [('H','phase'),('I','phase'),('Z','norm'),('Z','phase')]:
    for angle in [0.,.30]:
        j=410
        q=layout(load('B','Z').take([j]),angle)
        y=write(q,send(load('A',mode).take([j]),msg,7),[1]*7)[0]
        x=evolve(y,(0,60,256))
        for i,(k,theta,n,h,relative) in enumerate(precise(j,mode,msg,angle,4096 if angle and msg!='phase' or angle and mode!='Z' else 256)):
            if i<3:assert abs(float(theta)-(x[i,0,2,5]-x[i,0,0,5]))<1e-13
            rows.append(dict(pair=j,A=mode,B='Z',msg=msg,angle=angle,lag=k,phase=mp.nstr(theta,22),norm=mp.nstr(n,22),
                             h=mp.nstr(h,22),rel20=mp.nstr(relative,22)))
        print(rows[-1],flush=True)
save('precision',rows)
(DIR/'validation.txt').write_text('Historical unmodified code, worst component error '+str(max_err)+'\n55-digit checks passed. See precision.csv.\n')
