"""Illustrative checks on the smooth equations from paper 2, plus a modal comparison."""
import json
import subprocess
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import expm
from scipy.special import j0
from replay import R, D, NU, E, HERE, k0, w0, write

alpha=2.
def warp(r):
    return np.tanh(alpha*(r-R))/np.tanh(alpha)
def rate(r):
    return w0+k0*warp(r)
def grad(r):
    return k0*alpha*(1-np.tanh(alpha*(r-R))**2)/np.tanh(alpha)
def drive(f):
    return np.sin(E+np.sin(f))
def jac(r,f):
    return np.array([[-NU*drive(f), NU*(1-r)*np.cos(E+np.sin(f))*np.cos(f)], [grad(r),0]])
def rhs(t,y):
    r,f=y[:2]
    return np.r_[NU*(1-r)*drive(f),rate(r),(jac(r,f)@y[2:].reshape((2,2))).ravel()]
def primitive(r,f):
    period=2*np.pi
    cycles,rem=divmod(f,period)
    a=quad(lambda z:rate(z)/(1-z),R,r,epsabs=1e-13,epsrel=1e-13)[0]
    b=quad(drive,0,rem,epsabs=1e-13,epsrel=1e-13)[0]+cycles*period*np.sin(E)*j0(1.)
    return a-NU*b
def trajectory(r,f,t):
    ans=solve_ivp(rhs,(0,t[-1]),[r,f,1,0,0,1],method='DOP853',t_eval=t,
                  rtol=2e-12,atol=2e-14,max_step=.15)
    assert ans.success and np.all((ans.y[0]>0)&(ans.y[0]<1))
    return ans.y.T

if __name__=='__main__':
    stall=-w0/warp(0)
    rc=R+np.arctanh(-w0*np.tanh(alpha)/k0)/alpha
    print('kappa at first zero on [0,1]',stall,'equilibrium rho',rc)
    angles=[np.pi+np.arcsin(E),-np.arcsin(E)]
    controls=[]
    for kind,f in zip(('center','saddle'),angles):
        assert abs(rate(rc))<1e-14 and abs(drive(f))<1e-14
        J=jac(rc,f)
        h=1.
        sigma=np.sqrt(abs(J[0,1]*J[1,0]))
        q=(np.cos if kind=='center' else np.cosh)(sigma*h)
        M=expm(h*J)
        vals=np.linalg.eigvals(M)
        assert abs(np.trace(M)-2*q)<1e-13 and abs(np.linalg.det(M)-1)<1e-13
        B=(np.pi+1)*q
        # Use the installed Flow lab directly without editing its files or launching the UI.
        script="""import {lockPoint} from './web/flow-math.js'
const p=lockPoint(Math.PI,Number(process.argv[1]))
console.log(JSON.stringify([p.squares,p.modal.roots]))"""
        raw=subprocess.check_output(['node','--input-type=module','-e',script,str(B)],cwd=HERE.parent/'TriOcta_Lab')
        err=max(min(abs(complex(*z)-v) for z in pair) for pair in json.loads(raw) for v in vals)
        assert err<1e-13
        controls.append([kind,rc,f,sigma,h,q,2*q,B,err])
        print(kind,vals,'q',q,'B',B,'lab error',err)
    write('modal_controls.csv',['equilibrium','rho','phase','rate_magnitude','sample_interval','q','mode_a','lock_B_at_A_pi','max_lab_error'],controls)
    for name,r,f in [('running',R,0),('near center',rc+.04,angles[0])]:
        t=np.linspace(0,120,1201)
        sol=trajectory(r,f,t)
        H=np.array([primitive(z[0],z[1]) for z in sol[::10]])
        det=np.linalg.det(sol[:,2:].reshape((-1,2,2)))
        det_err=np.max(abs(det-(1-sol[:,0])/(1-r)))
        gain=abs(trajectory(r+D,f,t)[:,0]-trajectory(r-D,f,t)[:,0])/(2*D)
        print(name,'sampled G',gain.max(),'t',t[gain.argmax()],'H error',abs(H-H[0]).max(),
              'det error',det_err,'rho range',sol[:,0].min(),sol[:,0].max())
        assert det_err<1e-8 and abs(H-H[0]).max()<1e-9
    # A direct counterexample to the commutator lemma, even with c=0.
    X=np.array([[1.,0],[0,0]])
    Y=np.array([[0.,1],[0,0]])
    assert np.array_equal(X@Y-Y@X,Y)
