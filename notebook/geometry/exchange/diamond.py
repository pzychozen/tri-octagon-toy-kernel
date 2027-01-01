"""Independent mirror audit from labelled vertices in the drawing.
Inputs are only the M2/M3 receipts and the stated wells.
"""
from enclose import *
from collections import Counter
import json
P=Path(__file__).resolve().parent
series=json.loads((P/'source/Vesica_Mirrors.html').read_text(encoding="utf8").split('id="series">')[1].split('</script>')[0])
def start(t,lower,matched):
    c=Z(0,A(3).sqrt()/6)*(-1 if lower else 1)
    f=-A(1)/2-c
    center=c*(1-t)
    y=[(v-center)/f for v in (-Z(1)/2,3*c,Z(1)/2)]
    if matched:
        h=(3/sum(map(n2,y))).sqrt()
        y=[p*h for p in y]
    return y,f
def t_of_q(q):
    if q==Q(3,50):return A(0)
    d=aq(1-Q(3,50)/q).sqrt()
    return 2*(d/(1-d)).sqrt()
def flight(job):
    key,t,lower,matched=job
    for bits in [1200,2300,4200,7200,11500]:
        ctx.prec=bits
        u,v,w,trap,k,lam=prepare(bits)
        if key=='window':
            z=[Z(x,(-1 if lower else 1)*y)/1000000 for x,y in [(1493585,203584),(1509777,220493),(2008284,-318031)]]
        else:z,_=start(((-1 if t<0 else 1)*t_of_q(abs(t))) if key=='step' else aq(t),lower,matched)
        try:
            hits=[None,None]
            for i in range(min(1900,bits//4+30)):
                if i==1:m=float(score(z))
                a=coords(z,u,v,w)
                for j,c in enumerate((a,a[:3]+[-a[3],-a[4]])):
                    if hits[j] is None and test(c,trap)[0]:hits[j]=i
                if None not in hits:return [key,str(t),int(lower),int(matched),*hits,bits,m]
                z=update(z,k,lam)
        except ArithmeticError:continue
    raise ArithmeticError(job)
def root(d):
    # Avoid the branch cut by changing the chart.
    if d.real<0:return Z(0,1)*(-d).sqrt()
    return d.sqrt()
def pair(y):
    g=sum(y)/3;d=-sum((x-g)**2 for x in y)/3
    assert abs(d)>0
    r=root(d)
    return [g+r,g-r]
def frames():
    ctx.prec=2600
    _,_,_,_,k,lam=prepare(ctx.prec)
    with (P/'gaps.csv').open('w',newline='') as f:
        out=csv.writer(f)
        out.writerow('start n gap_approx within_approx upper_1x upper_1y upper_2x upper_2y'.split())
        for tag,t,ix,d0 in [('C',0,15,'0.0019778929759614'),('O',1,1,'0.0776206378521088')]:
            states=[start(A(t),side,True) for side in (False,True)]
            cross=[]
            for i in range(302):
                obs=[]
                for side,(z,orient) in enumerate(states):
                    scale=A(5).sqrt()/2 if t else A(1)
                    shift=Z(0,(-1 if side else 1)*A(3).sqrt()/6) if not t else Z(0)
                    for p,(x,y) in zip(z,series['tr'][tag][i]):
                        assert abs(orient*p-Z(x,-y if side else y))<A('1e-13')
                    if i: obs.append(pair([scale*orient*p+shift for p in z]))
                    states[side]=(update(z,k,lam),orient)
                if not i:continue
                upper,lower=obs
                ds=[abs(x-y) for x in upper for y in lower]
                lowerbound=min(x.lower() for x in ds);upperbound=min(x.upper() for x in ds)
                d=lowerbound.union(upperbound)
                assert lowerbound>0 and abs(upper[0]-upper[1])>0 and abs(lower[0]-lower[1])>0
                cross.append(d)
                out.writerow([tag,i,float(d),float(abs(upper[0]-upper[1])),*[float(y) for x in upper for y in (x.real,x.imag)]])
            assert all(cross[ix-1]<x for i,x in enumerate(cross,1) if i!=ix)
            assert abs(cross[ix-1]-A(d0))<A('1e-14')
            print(tag,'certified unique minimum',ix,cross[ix-1].str(30),flush=True)
def grid():
    jobs=[('grid',Q(j,256),s,m) for m in [True,False] for j in range(-256,257) for s in (0,1)]
    jobs+=list(dict.fromkeys(('step',Q(row[3])*d,s,True) for row in series['steps'] for d in (1,-1) for s in (0,1)))
    jobs.extend((name,x,s,True) for name,x in [('window',0),('slow',Q(8865,131072))] for s in (0,1))
    with ProcessPoolExecutor(9) as pool, (P/'diamond.csv').open('w',newline='') as f:
        out=csv.writer(f);out.writerow('test t_or_signed_q lower matched U H_U bits M1'.split())
        result={}
        for job,row in zip(jobs,pool.map(flight,jobs,chunksize=12)):
            out.writerow(row)
            result[job]=row[4:6]
            if len(result)%400==0:print(len(result),flush=True)
    counts=Counter()
    for raw,rows in enumerate(series['grid']):
        for j,(a,b,m1) in enumerate(rows):
            assert result['grid',Q(j-256,256),0,not raw]==[a,b]
            assert result['grid',Q(j-256,256),1,not raw]==[b,a]
            counts[b-a]+=1
    assert counts=={-1:522,1:504}
    print('Mirror leads',dict(counts))
    patterns=Counter()
    for k,u,v,q,m,t,ua,ub,ha,hb in series['steps']:
        assert Q(v-u,k+u+v)==Q(q)
        for x,U,H in [(Q(q),ua,ha),(-Q(q),ub,hb)]:
            assert result['step',x,0,True]==[U,H] and result['step',x,1,True]==[H,U]
        patterns[len({ua,ub,ha,hb})]+=1
    print('Menu counts',dict(patterns))
    for j in jobs[-4:]:print(j,result[j])
if __name__=='__main__':
    frames()
    if '--all' in sys.argv:grid()
