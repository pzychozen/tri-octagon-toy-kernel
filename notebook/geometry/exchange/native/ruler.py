"""Exact bracket checks from squared sides. Starts at 7D validator, independent of 5D supplied code."""
from certify import A,Z,P,stage,isolate,gauged,rot,n2,json
from collections import Counter
import csv
R=P.parent
assert __debug__
rt=A(3).sqrt()
def linear(x,y):
    v=[b-a for a,b in zip(x,y)]
    return lambda t:([a+t*b for a,b in zip(x,v)],v)
def kicked(p,k):
    def at(t):
        z=[x*rot(t*r) for x,r in zip(p,k)]
        return z,[x*Z(0,r) for x,r in zip(z,k)]
    return at
def contrasts(z,dz):
    u,v,w=[z[j-2]-z[j-1] for j in range(3)]
    x,y,t=[dz[j-2]-dz[j-1] for j in range(3)]
    edges=list(map(n2,(u,v,w)))
    de=[2*(a.conjugate()*b).real for a,b in ((u,x),(v,y),(w,t))]
    def pair(a,b,c):
        return Z(b+c-2*a,rt*(b-c))
    return pair(*edges),pair(*de),edges,de

def locate(path,ref):
    def values(t):
        u,v,s,d=contrasts(*path(t))
        u*=ref;v*=ref
        out=[(u.real,v.real,u.imag,'rel')]
        for j in range(3):
            a,b,c=s[j],s[j-2],s[j-1]
            x,y,z=d[j],d[j-2],d[j-1]
            out.extend([(b-c,y-z,b+c-2*a,'eq'+str(j)),(b+c-2*a,y+z-2*x,b-c,'avg'+str(j))])
        return out
    def find(j,n,which):
        assert n<=55
        l=A(j)/2**n;r=A(j+1)/2**n
        data=values(l.union(r));need=[]
        endpoints=None
        for i in which:
            f,df,other,kind=data[i]
            if abs(f)>0:continue
            if abs(df)>0:
                if endpoints is None:endpoints=(values(l),values(r))
                a,b=[v[i][0] for v in endpoints]
                assert abs(a)>0 and abs(b)>0
                if (a>0)==(b>0):continue
                if n>=34 and abs(other)>0:
                    assert n==34
                    hits.append((j,n,kind,1 if other>0 else -1,1 if df>0 else -1))
                    continue
            need.append(i)
        if need:
            find(j*2,n+1,need);find(j*2+1,n+1,need)
    hits=[]
    find(0,0,list(range(7)))
    return sorted(hits)

def run():
    with open(R/'source/diagonals.csv') as f:given=list(csv.reader(f))[1:]
    diagonal=[];rows=[]
    for label,c in zip(['3A','3B','4'],json.loads((P/'seeds.json').read_bytes())):
        o,*_=isolate(c['guess'],c['period'])
        rel=contrasts(o[0],[Z(0)]*3)[0].conjugate()
        assert abs(rel)>0
        for mode in ['chord','stages']:
            hits=Counter()
            for tick,x in enumerate(o[:-1]):
                if mode=='stages':
                    p,k=stage(x)
                    parts=[('amplitude',linear(x,p)),('kick',kicked(p,k))]
                else:parts=[('chord',linear(gauged(x),gauged(o[tick+1])))]
                for name,path in parts:
                    for j,n,kind,s,t in locate(path,rel):
                        key=[label,mode,tick,name,j,n,s,t]
                        hits[kind]+=1
                        if kind=='rel':diagonal.append(list(map(str,key)))
                        else:rows.append(key+[kind])
            print(label,mode,'relative diagonals',hits['rel'],'by marked side',
                  [hits['eq'+str(a)]+hits['avg'+str(a)] for a in range(3)],'all edge events',sum(hits.values())-hits['rel'])
    assert len(given)==34 and diagonal==given
    for tick in range(3):
        sub=[v for v in rows if v[:3]==['3B','stages',tick]]
        assert len(sub)==12
        assert len({(v[-1],v[6]) for v in sub})==12
        assert sum(v[3]=='kick' for v in sub)==1
    print('3B signed side tests: all 12 per tick, 11 amplitude and one kick.')
    with open(R/'side_events.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow('orbit path tick piece m n signCompanion signDerivative test'.split());w.writerows(rows)
    print('All 34 relative diagonal brackets and their signs match at 34 bits.',len(rows),'intrinsic side events.')
if __name__=='__main__':run()
