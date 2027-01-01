from quarter import modes, isolate, stage, chord, kick, gauge, load, R
def diagonals(path,ref):
    def eval_point(t):
        z,v=path(t)
        a,b=modes(z)
        u,v=modes(v)
        return a*b.conjugate()*ref,(u*b.conjugate()+a*v.conjugate())*ref
    def count(i,n):
        assert n<55
        l,h=R(i)/2**n,R(i+1)/2**n
        x,d=eval_point(l.union(h))
        if abs(x.real)>0: return []
        if abs(d.real)>0 and abs(x.imag)>0:
            a,b=[eval_point(t)[0].real for t in (l,h)]
            assert abs(a)>0 and abs(b)>0
            if (a>0)==(b>0):return []
            if n>=34:
                return [(i,n,1 if x.imag>0 else -1,1 if d.real>0 else -1)]
        return count(2*i,n+1)+count(2*i+1,n+1)
    return count(0,0)

# Validate every diagonal against both rotated half-ray counts.
from quarter import crossings,I
from verify_cross import inspect
import json,csv
def xy(z):
    return [[float(x.real),float(x.imag)] for x in z]
def run():
    tables=[]
    exact=[]
    for name,case in zip(['3A','3B','4'],load('native/seeds.json')):
        checked=inspect(case)
        orb,*_=isolate(case)
        a,b=modes(orb[0])
        ref=a.conjugate()*b
        assert abs(ref)>0
        for staged in [False,True]:
            pieces=[]
            hits=[]
            for j,z in enumerate(orb[:-1]):
                p,_,k=stage(z)
                l,r=gauge(z),gauge(orb[j+1])
                if staged:
                    segments=[('amplitude',chord(z,p),xy(z),xy(p)),('kick',kick(p,k),xy(p),list(map(float,k)))]
                else:
                    segments=[('chord',chord(l,r),xy(l),xy(r))]
                for kind,path,lft,rgt in segments:
                    rs=diagonals(path,ref)
                    counts=[]
                    for sign in (-1,1):
                        for a1,b1,turn,*_ in crossings(path,sign*I*ref):
                            counts.append((a1,b1,sign))
                    assert len(rs)==len(counts)
                    for i,n,sgn,d in rs:
                        assert n==34
                        assert sum((i>>(n-h))==m and s==sgn for m,h,s in counts)==1
                        hits.append([len(pieces),(i+0.5)/2**n,sgn,d])
                        exact.append((name,'stages' if staged else 'chord',j,kind,i,n,sgn,d))
                    for i,n,turn,*_ in crossings(path,ref):
                        assert turn==-1
                        hits.append([len(pieces),(i+0.5)/2**n,0,turn])
                    pieces.append([kind,j,lft,rgt])
            hits.sort()
            diag=[x for x in hits if x[2]]
            w=sum(x[3] for x in hits if not x[2])
            assert sum(-x[2]*x[3] for x in diag)==2*w
            print(name,'stages' if staged else 'chord','diagonals',len(diag),'perpendicular',-w,'net diagonal count',2*w)
            tables.append(dict(name=name,staged=staged,w=w,n=len(diag),events=hits,pieces=pieces))
    with open('diagonals.csv','w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(['orbit','rule','tick','piece','m','n','sign_Im_S','sign_dReS'])
        wr.writerows(exact)
    with open('motion.json','w') as f:json.dump(tables,f,separators=(',',':'))
if __name__=='__main__':run()
