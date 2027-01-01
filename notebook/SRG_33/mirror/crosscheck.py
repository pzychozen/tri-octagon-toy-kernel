"""Supplement B, numerical cross-checks only. Python 3.11+, mpmath 1.3.0, NumPy 2.x.
No call to a zeta evaluator, functional equation, or zero table. Uses the coordinate table from Addendum A.
"""
from pathlib import Path
import csv
import numpy as np
import mpmath as mp

def em(s, N=100, terms=64):
    # Euler-Maclaurin applied at the lower limit of the tail.
    n=mp.mpf(N)
    y=mp.fsum(mp.power(k,-s) for k in range(1,N))
    y+=n**(1-s)/(s-1)+n**(-s)/2
    for j in range(1,terms+1):
        y+=mp.bernoulli(2*j)*mp.rf(s,2*j-1)*n**(1-s-2*j)/mp.factorial(2*j)
    return y

def Z(s):
    return mp.pi**(-s/2)*mp.gamma(s/2)*em(s)

def F(u):
    p=mp.fprod(u-j for j in range(1,12,2))
    return mp.mpf(65520)/691*p/(128*mp.pi**6)*Z(u)*Z(u-11)

def G(u):
    return mp.mpf(65520)/691*mp.gamma(u)/(2*mp.pi)**u*em(u)*em(u-11)

def shell_M(u,data):
    v=12-u
    tot=1/(u-12)-1/u
    for n,A,B in data:
        c=mp.mpf(91*A+600*B)/691
        q=2*mp.pi*n
        tot+=c*(mp.gammainc(u,q,mp.inf)/q**u+mp.gammainc(v,q,mp.inf)/q**v)
    return tot

def check_mellin():
    table=Path(__file__).resolve().parent.parent/'shells/independent/theta/shells.csv'
    with table.open(encoding='utf-8') as handle:
        data=[tuple(int(row[k]) for k in ('n','E8_cubed','Leech')) for row in list(csv.DictReader(handle))[:36]]
    assert len(data)==36
    mp.mp.dps=150
    print("Euler-Maclaurin cross-check with 36 shells from Addendum A")
    for a,b in [('.19','1.2'),('.64','8.3'),('.82','14.3')]:
        s=mp.mpc(a,b)
        Q=lambda v:Z(1-v)/Z(v)
        e=[abs(shell_M(11+s,data)-G(11+s)),
           abs(G(11+s)-F(11+s)),abs(G(11+s)-G(1-s)),
           abs(G(-10-s)-G(22+s)),abs(Q(s)*Q(s+11)-1),abs(Q(s+22)-Q(s))]
        print("s =",a,"+",b,"i ; errors",*(mp.nstr(x,4) for x in e))
        assert max(e)<mp.mpf('1e-48')
    print("Columns: folded shells / duplication / reflection / second reflection / reciprocal / period")

def evolution():
    size=24
    xx,yy=np.meshgrid(np.arange(size)*2*np.pi/size,np.arange(size)*2*np.pi/size,indexing='ij')
    k=np.fft.fftfreq(size)*size
    rho=np.hypot(k[:,None],k[None,:])
    # Each shell uses the exact radius. Orthonormal FFT, mean over modes.
    # The entropy multiplier alpha is 1. D = Psi*field, scaling is 2.
    eps=1e-6
    L=1.0
    dt=0.002
    beta=.5
    kappa=.05
    def measure(q):
        power=abs(np.fft.fft2(q,norm="ortho"))**2
        return power, np.sum(rho*power)/(eps+np.sum(power))
    def step(q,psi):
        y=np.fft.fft2(q,norm="ortho")*(1-dt*rho**2*(1+beta*np.tanh(psi/L)))
        z=np.fft.ifft2(y,norm="ortho").real+kappa*np.tanh(psi*q/2)
        return np.exp(L)*z/np.sqrt(eps**2+np.mean(measure(z)[0]))
    q=3*np.cos(4*xx)+2*np.cos(4*yy)
    r=np.roll(q,-1,axis=0)
    max_shift=max_psi=max_power=0
    for t in range(25):
        m,p=measure(q)
        n,h=measure(r)
        max_shift=max(max_shift,np.max(abs(r-np.roll(q,-1,axis=0))))
        max_psi=max(max_psi,abs(p-h))
        max_power=max(max_power,np.max(abs(m-n))/np.max(m))
        if t in [0,1,8,16,24]:
            print("step",t,"Psi",format(p,'.12f'),format(h,'.12f'))
        if t<24:
            q,r=step(q,p),step(r,h)
    print("max shift, Psi and relative modal power errors",*(format(v,'.3g') for v in (max_shift,max_psi,max_power)))
    assert max(max_shift,max_power,max_psi)<1e-9

def zeros():
    mp.mp.dps=70
    for a in (mp.mpf('1.5'),mp.mpf('.75')):
        for sign in (-1,1):
            x=-a+sign*mp.sqrt(a*a-1)
            w=mp.log(x)/mp.log(16)
            err=abs(2*a+2*mp.cosh(mp.log(16)*w))
            # Verify the multiplier before any shift to unitary coordinates.
            u=6+w
            b=16**(6-u)
            err=max(err,abs(1+2*a*b+b*b))
            assert err<mp.mpf('1e-60')
            print('a',a,'normalized real part',mp.nstr(mp.re(u)-mp.mpf(11)/2,14),
                  'height (principal)',mp.nstr(mp.im(u),14),'error',mp.nstr(err,3))
if __name__=='__main__':
    check_mellin()
    evolution()
    zeros()
