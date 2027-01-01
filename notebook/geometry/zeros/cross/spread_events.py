from check_gap import isolate,load,stage,kick,geom,sign,R,delayed
def count(path,j,avg,log):
    def test(t):
        v,d=geom(*path(t))
        def proj(g):
            return g[j] if avg else g[(j+2)%3]-g[(j+1)%3]
        return proj(v),proj(d)
    def one(a,b,n):
        assert n<72
        x,dx=test(a.union(b))
        if abs(x)>0:return 0
        if abs(dx)>0:
            if sign(test(a)[0])==sign(test(b)[0]):return 0
            v=geom(*path(a.union(b)))[0]
            companion=(v[(j+2)%3]-v[(j+1)%3]) if avg else v[j]
            if n>=40 and abs(companion)>0:
                log.append((a, b, ('mean' if avg else 'eq')+'ABC'[j],sign(companion),sign(dx)))
                return 1
        w=(a+b)/2
        return one(a,w,n+1)+one(w,b,n+1)
    return one(R(0),R(1),0)
def sweep(orb,d):
    results=[]
    for tick,x in enumerate(orb[:-1]):
        p,_,k=stage(x)
        amt=[0]*6
        for l,h,m in [(0,1,0),(1,8,1),(8,9,2),(9,10,3),(10,17,4),(17,18,5)]:
            def curve(u):
                t=(l+(h-l)*u)/18
                S=lambda v:v*v*(3-2*v)
                W=[S(18*t),R(1),S(9-18*t),-S(18*t-9),R(-1),-S(18-18*t)][m]
                T=lambda v:108*v*(1-v)
                V=[T(18*t),R(0),-T(9-18*t),-T(18*t-9),R(0),T(18-18*t)][m]
                return ([a+(t-d*W if j==0 else t)*(b-a) for j,(a,b) in enumerate(zip(x,p))],[(h-l)*(1-d*V if j==0 else 1)*(b-a)/18 for j,(a,b) in enumerate(zip(x,p))])
            log=[]
            amt=[a+count(curve,i//2,i%2,log) for i,a in enumerate(amt)]
            save(log,tick,'amplitude',l,h)
        log=[]
        kicks=[count(kick(p,k),j,avg,log) for j in range(3) for avg in (0,1)]
        save(log,tick,'kick',0,18)
        results.append([a+b for a,b in zip(amt,kicks)])
    return results
import csv
records=[]
def save(log,tick,kind,l,h):
    log.sort(key=lambda row:float(row[0]))
    for first,second in zip(log,log[1:]): assert first[1]<second[0]
    for a,b,name,companion,der in log:
        records.append([m,tick,kind,format(float((l+(h-l)*(a+b)/2)/18),'.13f'),name,companion,der])
orb,*_=isolate(load('native/seeds.json')[1])
for m in [0,36000,36608,36609,37000]:
 d=R(m)/1000000
 rows=sweep(orb,d)
 winding=delayed(orb,d)
 print(m,rows,'events',sum(map(sum,rows)),'winding',winding)

 assert sum(row[5]>0 and row[4]=='eqA' and row[6]==1 for row in records if row[0]==m) - sum(row[5]>0 and row[4]=='eqA' and row[6]==-1 for row in records if row[0]==m) == winding
with open('progress.csv','w',newline='') as f:
 writer=csv.writer(f)
 writer.writerow(['spread_millionths','tick_from_zero','piece','approx_fraction','test','companion_sign','derivative_sign'])
 writer.writerows(records)
