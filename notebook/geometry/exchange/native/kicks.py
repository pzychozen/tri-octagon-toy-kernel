"""Can every channel advance its own phase monotonically through its kick?"""
from certify import *
from itertools import product

def check(z):
    p,k=stage(z)
    a,b,_=modes(p)
    def box(l,r,t=0):
        coords=[x*rot(q*u.union(v)) for x,q,u,v in zip(p,k,l,r)]
        f,g,h=modes(coords)
        limits=[(f*a.conjugate()).real/n2(a),(g*b.conjugate()).real/n2(b)]
        if all(x>A('0.0001') for x in limits):
            return [float(v.lower()) for v in limits]+[1]
        assert t<21,(l,r,limits)
        j=t%3
        m=(l[j]+r[j])/2
        e=r.copy();e[j]=m
        s=l.copy();s[j]=m
        x,y=box(l,e,t+1),box(s,r,t+1)
        return [min(x[0],y[0]),min(x[1],y[1]),x[2]+y[2]]
    print(box([A(0)]*3,[A(1)]*3))
if __name__=='__main__':
    case=json.loads((P/'seeds.json').read_text())[1]
    orbit,*_=isolate(case['guess'],3)
    for x in orbit[:-1]:check(x)
