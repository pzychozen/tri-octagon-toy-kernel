"""Build two diagrams from the validated 3B return, with display coordinates only."""
import csv, json, math
from pathlib import Path
import numpy as np
root=Path(__file__).parent
case=json.loads((root/'native/cycles.json').read_bytes())['cases'][1]
states,pre=[np.array(case[k])@np.array([1,1j]) for k in ['states','pre']]
ks=np.array(case['kicks'])
events=list(csv.DictReader((root/'side_events.csv').open()))
w=np.exp(2j*np.pi/3)
basis=np.array([[1,w,w**2],[1,w**2,w]]).T/3
def vec(z):return [round(z.real,11),round(z.imag,11)]
def triangle(z):
    g=z.mean();q=-np.mean((z-g)**2)
    return dict(z=list(map(vec,z-g)),off=vec(np.sqrt(q)),lens=[round(abs(z[j-2]-z[j-1])**2,9) for j in range(3)])
rows=[]
for e in events:
    if e['orbit']!='3B':continue
    assert e['path']=='stages'
    tick=int(e['tick']);t=(int(e['m'])+.5)/2**int(e['n'])
    z=states[tick]*(1-t)+pre[tick]*t if e['piece']=='amplitude' else pre[tick]*np.exp(1j*ks[tick]*t)
    a,b=z@basis
    phi=np.angle(-a/b)/2
    mark=round(phi*12/np.pi)%12
    assert abs(np.sin(phi-mark*np.pi/12))<1e-7
    rows.append(dict(**triangle(z),piece=e['piece'],tick=tick,t=round(t,9),kind=e['test'],mark=mark))
assert len(rows)==36
for j in range(3):
    idx={r['mark'] for r in rows if int(r['kind'][-1])==j}
    assert len(idx)==4 and len({v%3 for v in idx})==1
    assert set(r['mark'] for r in rows if r['tick']==j)==set(range(12))
t0=.441710622199024094866;dc=.0366088723633972969044
def S(t):
    u=np.clip(t,0,1)
    return u*u*(3-2*u)
def L(t):return S(t*18)*S(9-18*t)
models=[]
for d,expected in [(0,-3),(.036,-3),(dc,None),(.037,-2)]:
    zs=states[1]+np.array([t0-d,t0,t0])*(pre[1]-states[1])
    img=triangle(zs);img.update(d=d,w=expected)
    if expected is None:img['off']=[0,0]
    else:
        path=[]
        t=np.unique(np.r_[np.linspace(0,1,32769),t0+np.linspace(-.005,.005,16385)])[:,None]
        for i in range(3):
            tau=t-(L(t)-L(1-t))*np.array([d,0.,0.])
            path.extend([states[i]+tau*(pre[i]-states[i]),pre[i]*np.exp(1j*ks[i]*np.linspace(0,1,1025)[:,None])])
        a,b=(np.vstack(path)@basis).T
        q=a/b
        step=np.angle(q[1:]/q[:-1])
        assert max(abs(step))<.1
        assert abs(step.sum()/2/np.pi-expected)<1e-8
        img['bearing']=round(float((np.angle(-q[0])/2)*180/np.pi),5)
    models.append(img)
s=(root/'ui/lab.html').read_text(encoding='utf8').replace('@@MODEL@@',json.dumps([models,rows],separators=(',',':')))
(root/'The_3B_Clock.html').write_bytes(s.encode())
print('3B stages, 36 events. Per tick all twelve lines occur. Marked label and ray indices:')
for j in range(3):print(j,sorted({v['mark'] for v in rows if v['kind'][-1]==str(j)}))
