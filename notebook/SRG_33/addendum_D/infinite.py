"""Two positive infinite comparisons. Uses Arb ball arithmetic, no zero table.
Run using python-flint 0.9.0. Only grade() reads the saved target intervals.
"""
from flint import arb as R, arb_series as S, arb_mat as Mat, ctx
from math import comb, factorial
import json, os
from pathlib import Path
import hashlib
ctx.prec=int(os.environ.get("BITS","6400"))
N=64
J=32768
ORDER=151
LIMIT=132
alpha=R(9)/400
def ok(test,msg):
    if not test:raise ArithmeticError(msg)
def xi(t):
    return t*(t-1)*t.zeta()*((t/2).lgamma()-t/2*R.pi().log()).exp()/2
def head_moments(center, n):
    ctx.cap=4*n+2
    z=S([0,1])
    if center==0:
        F=xi(z+R(1)/2)
        ok(all(F[j].contains(0) for j in range(1,4*n,2)),'evenness')
        F=S([F[2*j] for j in range(2*n+1)])
    else:
        F=xi(R(1)/2+(z+R(9)/4).sqrt())
    g=F.log().derivative()
    return [(-100)**j*g[j] for j in range(2*n)]
def tail():
    # y=100 (log j/(2 pi j))^2, with unshifted mass t_j=y/100.
    r=[];ctx.cap=2*ORDER+3
    z=S([0,1])
    for i in range(ORDER+1):
        k=2*i+2;ctx.cap=k+1
        r.append((z+k).zeta(J)[k]*factorial(k)*(5/R.pi())**k/100)
        ok(r[-1]>0,(i,r[-1].str(9)))
    bound=100*(R(J).log()/(2*R.pi()*J))**2
    ok(bound<R(3)/10**7,'tail bound')
    # b=y/(1+alpha*y), dnu_b=dnu/(1+alpha*y)
    b=[]
    for i in range(LIMIT+1):
        if i>ORDER:
            b.append(R(0,r[0]*bound**i)); continue
        val=R(0)
        for j in range(ORDER-i,-1,-1):
            val=r[i+j]*comb(i+j,i)-alpha*val
        # Alternating series remainder bounded by first omitted term.
        e=comb(ORDER+1,i)*alpha**(ORDER+1-i)*r[0]*bound**(ORDER+1)
        ok((ORDER+1)*alpha*bound<1,'alternation')
        b.append(val+R(0,e))
    # Cos(n theta) = T_n(1-2 alpha b) via a polynomial recurrence.
    p=[R(1)]; q=[R(1),-2*alpha]; result=[]
    for n in range(LIMIT+1):
        result.append(18*sum(x*y for x,y in zip(p,b)))
        ext=q+[R(0)]
        qn=[2*x-4*alpha*y-w for x,y,w in zip(ext,[R(0)]+q,p+[R(0),R(0)])]
        p,q=q,qn
    return r,b,result
def diag(A,last=False):
    # no-pivot Schur elimination, strictly positive ball at every step
    n=A.nrows()
    a=[[A[i,j] for j in range(n)] for i in range(n)]
    piv=[]
    for k in range(n):
        v=a[k][k];ok(v>0,('indeterminate pivot',k,v.str(6)));piv.append(v)
        for i in range(k+1,n):
            c=a[i][k]/v
            for j in range(k+1,n):a[i][j]-=c*a[k][j]
    return piv[-1] if last else min(x.lower() for x in piv)
def make(center,n,r,b,extra):
    raw=head_moments(center,n+center)
    sub=b if center else r
    p=[v-sub[i] for i,v in enumerate(raw)]
    A,B=[Mat([[p[i+j+k] for j in range(n)] for i in range(n)]) for k in (0,1)]
    mins=[diag(M) for M in (A,B,A-B)]
    # For the fitted branch, a positive next Schur complement proves
    # strict failure at degree 2n, independently of subtracting close values.
    defect=None
    if center:
        extended=Mat([[p[i+j] for j in range(n+1)] for i in range(n+1)])
        pivot=diag(extended,True)
        defect=18*(4*alpha)**(2*n)*pivot/2
        ok(defect>0,'Schur defect')
        print('first omitted raw lag',2*n,'positive deficit',defect.str(15),flush=True)
    # First n-1 columns shift exactly. Enclose only the last column.
    sol=A.solve(Mat([[p[n+i]] for i in range(n)]))
    T=Mat([[int(i==j+1) if j<n-1 else sol[i,0] for j in range(n)] for i in range(n)])
    I=Mat([[int(i==j) for j in range(n)] for i in range(n)])
    v=Mat([[int(i==0)] for i in range(n)])
    if center:
        X=I-2*alpha*T
    else:
        L=(I+alpha*T).inv()
        X=L*(I-alpha*T)
        v=L*v
    w=X*v
    a=Mat([p[:n]])
    out=[]
    for j in range(LIMIT+1):
        out.append(18*(a*v)[0,0]+extra[j])
        v,w=w,2*X*w-v
    print('center',center,'N',n,'min pivot enclosures',*[a.str(10) for a in mins],flush=True)
    return out,defect
def grade(predictions):
    # Direct expansion at s=2. The center-0 branch uses neither these
    # coefficients nor the Addendum A inputs to build its operator.
    ctx.cap=LIMIT+2
    z=S([0,1])
    c=xi((2+z)/(1-z)).log().derivative()*(1-z)**2
    true=[2*c[0]]+[c[k] for k in range(1,LIMIT+1)]
    f=Path(__file__).with_name('enclosures.json').read_bytes()
    ok(hashlib.sha256(f).hexdigest()=='0d1dda7e18bbdf677f2228664adc22780b9330ada96a7923ee01603fbb63508d','A hash')
    raw=json.loads(f)['binary_c_endpoint_numerators']
    for i,(a,b) in enumerate(raw):
        scale=2**(1280-int(i==0))
        ok(int(a)<=true[i]*scale and true[i]*scale<=int(b),('certificate',i))
    print('Arithmetic 0..64 contained in archived integer intervals')
    obj={}
    for (center,n),(out,defect) in predictions.items():
        dif=[abs(x-y) for x,y in zip(out,true)]
        norm=[abs(x/out[0]-y/true[0]) for x,y in zip(out,true)]
        print('center',center,'N',n,'agreement with archived intervals',sum((int(a)<=x*2**(1280-int(i==0)) and x*2**(1280-int(i==0))<=int(b)) for i,((a,b),x) in enumerate(zip(raw,out))))
        stop=next((j for j,w in enumerate(dif) if w>0),None)
        if center:
            ok(all(dif[j].contains(0) for j in range(2*n)),'interpolation')
            ok((true[2*n]-out[2*n]).overlaps(defect),'raw gap')
            print('exact matched through',2*n-1,'normalized first gap',(defect/true[0]).str(14),'resolved by direct comparison at',stop)
            dif[2*n]=defect
            norm[2*n]=defect/true[0]
        else:ok(stop==0,'hidden mismatch')
        for i in [0,1,16,32,63,64,65,66,96,128,129,130]:
            print('lag',i,'abs',dif[i].str(9),'normalized',norm[i].str(9))
        print('max 0..64 abs',max(a.upper() for a in dif[:65]).str(10),'norm',max(a.upper() for a in norm[:65]).str(10),'normalized 0..132',max(a.upper() for a in norm).str(10))
        obj[f'{center}_{n}']=[dict(lag=j,absolute_error=a.str(16),normalized_error=b.str(16)) for j,(a,b) in enumerate(zip(dif,norm))]
    Path('errors.json').write_text(json.dumps(obj,indent=1)+'\n')
if __name__=='__main__':
    print('bits',ctx.prec,flush=True)
    r,b,extra=tail()
    print('tail mass raw',r[0].str(18),'arithmetic',extra[0].str(18))
    cases=[(0,8),(0,16),(0,32),(0,N),(1,33),(1,65)]
    predictions={(center,n):make(center,n,r,b,extra) for center,n in cases}
    grade(predictions)
