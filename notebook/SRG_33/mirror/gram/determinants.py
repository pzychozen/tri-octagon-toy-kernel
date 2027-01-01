"""Optional independent finite diagnostic. Python 3.12 + python-flint 0.9.0.
Uses a zeta Taylor series at 2 for the xi cases. No zero locations.
"""
from flint import arb, arb_series as S, arb_mat, ctx

def expansions(n):
    ctx.cap=n+3
    z=S([0,1])
    s=(2+z)/(1-z)
    def B(L):
        f=L.derivative()*(1-z)**2
        return [2*f[0]]+[f[j] for j in range(1,n+1)]
    logxi=(s*(s-1)*s.zeta()).log()+(s/2).lgamma()-(s/2)*arb.pi().log()
    r=((s-arb(1)/2)*arb(16).log()).exp()
    yield 'xi', B(logxi)
    for a in (arb(3)/4,arb(3)/2):
        logH=(r+1/r+2*a).log()
        yield 'H '+str(float(a)), B(logH)
        yield 'xi times H '+str(float(a)), B(logxi+logH)

def test(h):
    if not h[0]>0: raise ArithmeticError('Unresolved variance')
    scalar=None
    for i in range(1,len(h)):
        if abs(h[i])>h[0]:
            scalar=i
            break
        if not abs(h[i])<h[0]: raise ArithmeticError("Inconclusive scalar comparison")
    a=[]
    v=h[0]
    for n in range(1,len(h)):
        k=(h[n]-sum(a[i-1]*h[n-i] for i in range(1,n)))/v
        if abs(k)>1:
            return scalar,n,k
        if not abs(k)<1:
            raise ArithmeticError(('Unresolved sign',n,k))
        a=[p-k*q for p,q in zip(a,reversed(a))]+[k]
        v=v*(1-k*k)
        if not v>0:raise ArithmeticError('Lost precision')
    return scalar,None,k
if __name__=='__main__':
    N=24
    for ctx.prec in (4096,5120):
        print('bits',ctx.prec,'through lag',N)
        for label,h in expansions(N):
            n,m,k=test(h)
            for lag in range(1,(m or N)+1):
                det=arb_mat([[h[abs(j-i)] for j in range(lag+1)] for i in range(lag+1)]).det()
                if not (det<0 if lag==m else det>0):
                    raise ArithmeticError(('Direct determinant test failed',label,lag))
            print(label,'first scalar failure',n,'first reflection failure',m,
                  'reflection at stop',k.str(15),'determinants confirmed')
