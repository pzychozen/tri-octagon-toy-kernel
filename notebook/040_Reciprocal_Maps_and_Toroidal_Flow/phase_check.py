"""Scalar equations (8) and (9) in the March draft. No PDE approximations.
Run from CMD after conda activate torment, python -B phase_check.py.
"""
from pathlib import Path
from functools import lru_cache
import csv,json
import numpy as np
from scipy.optimize import brentq
from scipy.special import roots_legendre

HERE=Path(__file__).resolve().parent
A=.01
p=12/np.pi
period=np.pi/6

@lru_cache(None)
def rule(n):
    x,w=roots_legendre(n)
    return (x+1)/2,w/2


def solve(gamma,eta,k0=1.,phi0=0.,order=24):
    # Unwrapped advance s = phi - phi0. Solve for zero of kappa^(2-p).
    assert gamma>0 and 0<=eta<1 and k0>0
    budget=gamma*k0**(2-p)/((p-2)*A)
    def used(s):
        return s+eta*(np.sin(12*(phi0+s))-np.sin(12*phi0))/12
    end=brentq(lambda s:used(s)-budget,0,budget+1,xtol=1e-13)
    # Integrate dt/dphi = kappa^(-1)/gamma in pieces no longer than pi/6.
    # Concentrate nodes at the integrable endpoint in the last two pieces.
    edges=np.linspace(0,end,1+max(2,int(np.ceil(end/period))))
    lo,hi=edges[:-1,None],edges[1:,None]
    u,w=rule(order)
    s=lo+(hi-lo)*u
    ds=(hi-lo)*w
    s[-2:]=hi[-2:]-(hi-lo)[-2:]*u**4
    ds[-2:]=(hi-lo)[-2:]*4*u**3*w
    rem=(p-2)*A/gamma*((end-s)+eta/6*np.cos(6*(2*phi0+end+s))*np.sin(6*(end-s)))
    weights=ds*np.maximum(rem,0)**(1/(p-2))/gamma
    T=weights.sum()
    avg=(weights*np.cos(12*(phi0+s))).sum()/T
    assert np.isclose(T*(1+eta*avg),k0**(1-p)/(A*(p-1)),rtol=1e-8,atol=1e-10)
    T0=k0**(1-p)/(A*(p-1))
    assert abs(T-T0)<=eta*(1+abs(np.sin(12*phi0)))/(12*gamma*k0)+1e-9
    return T,end,avg


def write(name,rows):
    with (HERE/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)


if __name__=='__main__':
    examples=[]
    for eta in (0,.5,.95):
        t,s,c=solve(1,eta)
        examples.append(dict(eta=eta,T=t,phase_advance=s,pi_turns=s/np.pi,time_mean_cos=c))
    print(examples)
    write('collapse_times.csv',examples)
    runs=[]
    d=json.loads((HERE/'explorer_checks.json').read_text())
    for row in d['scan']:
        g=row['gamma']
        for j in range(30):
            k0=1+.1*j/30
            phi0=np.pi*j/30
            t,end,avg=solve(g,.95,k0,phi0,32)
            other=solve(g,.95,k0,phi0,48)[0]
            runs.append(dict(gamma=g,trial=j,k0=k0,phi0=phi0,T=t,turns=end/np.pi,
                             time_mean_cos=avg,quadrature_change=abs(other-t),past20=int(t>20)))
        assert row['count']==sum(r['past20'] for r in runs[-30:])
    print('Earliest',min(runs,key=lambda r:r['T']))
    print('Latest',max(runs,key=lambda r:r['T']))
    print('Largest quadrature change',max(r['quadrature_change'] for r in runs))
    print('Survive t=20',sum(r['past20'] for r in runs),'of',len(runs),'minimum distance to 20',min(abs(r['T']-20) for r in runs))
    write('transport_scan.csv',runs)
