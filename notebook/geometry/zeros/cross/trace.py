"""Plot numerical samples of a small neighborhood. The sign checks are in spread_events.py."""
import spread_events  # regenerates progress.csv and audits the five schedules
from check_gap import isolate,load,stage,projection,R
from pathlib import Path
import csv,json
p=Path(__file__).resolve().parents[1]
orb=isolate(load('native/seeds.json')[1])[0]
z=orb[1];pre=stage(z)[0]
records=list(csv.reader((p/'progress.csv').open()))[1:]
runs=[]
for m in [36608,36609]:
    d=R(m)/1000000
    def at(t):
        assert t>R(1)/18 and t<R(4)/9
        val=projection([x+(t-d if j==0 else t)*(y-x) for j,(x,y) in enumerate(zip(z,pre))])[0]
        return [float(val.real),float(val.imag)]
    rows=[r for r in records if int(r[0])==m]
    a=R(rows[14][3]);b=R(rows[19][3]);mid=(a+b)/2
    pts=[at(mid+(b-a)*R(i)/200) for i in range(-120,121)]
    peak=max(abs(complex(*u)) for u in pts)
    events=[[*r[1:4],r[4],int(r[5]),int(r[6]),at(R(r[3]))] for r in rows[14:20]]
    assert len(list(r for r in rows if r[4]=='eqA' and r[5]=='1'))==(3 if m==36608 else 4)
    print(m,[(r[3],r[-1]) for r in events])
    runs.append(dict(pts=pts,peak=peak,events=events))
a,b=[[r for r in records if int(r[0])==m] for m in [36608,36609]]
assert len(a)==len(b)==40 and [i for i in range(40) if a[i][4:]!=b[i][4:]]==list(range(14,20))
assert [r[4] for r in a[14:20]]==[r[4] for r in b[14:20]][::-1]
for r,q in zip(a[14:20],b[14:20][::-1]):
    assert r[5]!=q[5] and r[6]==q[6]
assert [sum(r[1]==str(j) for r in a) for j in range(3)]==[14,14,12]
for j in range(3):
    from collections import Counter
    assert Counter(r[4] for r in a if int(r[1])==j)==Counter(r[4] for r in b if int(r[1])==j)
(p/'Three_Zeros_3B.html').write_text((p/'viewer.in').read_text(encoding='utf8').replace('@@DATA@@',json.dumps(runs,separators=(',',':'))),encoding='utf8')
