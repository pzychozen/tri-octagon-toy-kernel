"""Recheck four sampled maxima using the analytic grid nodes at 80 digits."""
import mpmath as mp
from replay import write

mp.mp.dps=80
m=mp.mpf
r0,d,nu,E=m('.618'),m('.000001'),m('.08'),m('.24476')
cases=[(24,17,18,72),(93,47,18,439),(369,89,5,449),(1473,515,13,457)]

def check(n,i,j,step):
    k=m('1.5')+m('4.5')*i/(n-1)
    w=m('.03')*(m('.2')/m('.03'))**(m(j)/23)
    def advance(r,t):
        return r+nu*(1-r)*mp.sin(E+mp.sin(w*t+k*mp.tan(r-r0)))
    low,high=r0-d,r0+d
    peak=1
    clip=merge=None
    for t in range(12000):
        x,y=advance(low,t),advance(high,t)
        if clip is None and (min(x,y)<0 or max(x,y)>1):
            clip=t+1
        low,high=max(0,min(1,x)),max(0,min(1,y))
        gain=abs(high-low)/(2*d)
        if gain>peak:
            peak,when,span=gain,t+1,(low,high)
        if low==high:
            merge=t+1
            break
    assert when==step
    row=[n,i,j,k,w,peak,when,*span,clip,merge]
    return [mp.nstr(x,24) if isinstance(x,mp.mpf) else x for x in row]

rows=[check(*case) for case in cases]
write('precision.csv',['kappa_count','i','j','kappa','omega','gain','peak_step','rho_minus_at_peak',
                       'rho_plus_at_peak','first_clip','first_equal'],rows)
for row in rows:
    print(*row)
