"""Exact scan of positive vertical shortfalls. Run scan.py first, then this script."""
from csv import DictReader, DictWriter
from math import gcd, isqrt
from scan import base, compare, event, fmt, short

if not __debug__:
    raise RuntimeError("Enable assertions")

limit = 4691
rn, rprod = 6119, 37338477


def formula(k):
    m = k+1
    u = next(j for j in range(isqrt(m),0,-1) if m%j==0)
    v = m//u
    # The Euler scan minimises over inverse pairs, even when G = E.
    _, p, q = min((i*j*(k+i)*(k+j),i,j)
                  for i in range(2,k) if gcd(i,k)==1 for j in [pow(i,-1,k)])
    for name,a,b in (("G",u,v),("E",p,q)):
        s = a*b
        outer = (s,(k+a)*(k+b))
        inner = (s+k*a,s+k*b)
        yield name,event(k,(outer[0]*outer[1],[outer,inner]),a,b)


def main():
    with (base/"gaps.csv").open(encoding="utf-8") as src:
        direct = {int(row["K"]):row for row in DictReader(src)}
    assert sorted(direct) == list(range(3,1001))
    hits = []
    counts = {k:[0,0,0,0] for k in ("G","E")}
    for k in range(3,limit+1):
        for name,ev in formula(k):
            r,n = ev["inner_radius"],ev["product"]
            cmp = compare(rprod,n,rn-r)
            bucket = 0 if r*r == n else cmp+2
            counts[name][bucket] += 1
            if k in direct:
                ref = direct[k]
                assert all(ref[name+"_"+label] == str(value) for label,value in ev.items())
                assert ref[name+"_shortfall_vs_baseline"] == ("zero","lt","eq","gt")[bucket]
            if bucket in (1,2):
                hits.append(dict(K=k,event=name,u=ev["u"],v=ev["v"],product=n,
                                 inner_radius=r,offset=ev["offset"],shortfall_decimal=fmt(short(ev)),
                                 vs_baseline=("lt" if cmp<0 else "eq")))
    with (base/"vertical.csv").open("w",newline="",encoding="utf-8") as stream:
        writer = DictWriter(stream,fieldnames=list(hits[0]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(hits)
    print("Agreement with direct scan through K=1000. Vertical scan through K =",limit)
    print("Event   zero   positive below   positive equal   above")
    for name,arr in counts.items():
        print(name,*arr)
        print("Last hit",max(row["K"] for row in hits if row["event"]==name))
    after = {key:[(r["K"],r["u"],r["v"]) for r in hits if r["event"]==key and r["K"]>1000] for key in counts}
    print("Later hits",after)
    assert after["G"] == after["E"] == [(j*(j+1)-1,j,j+1) for j in range(32,69)]


if __name__ == "__main__":
    main()
