"""Research 044. Read archived tables only. Independent ring-sampling control."""
from pathlib import Path
import csv, io, re
from collections import defaultdict
from zipfile import ZipFile
import numpy as np

HERE = Path(__file__).resolve().parent
def save(name, records):
    with (HERE/name).open('w', newline='', encoding='utf-8') as stream:
        w = csv.DictWriter(stream, fieldnames=list(records[0]))
        w.writeheader()
        w.writerows(records)

def integral(y, x):
    return np.sum((y[..., :-1]+y[..., 1:])*.5*np.diff(x), axis=-1)

def lock_review(z):
    # Read both the master chart and the original trials. Keep the seed pairing.
    pattern = re.compile(r'_h(\d+)_n(\d+)_(heading|position)_s(\d+)_(\d+)_')
    def key(name):
        h, n, mode, a, b = pattern.search(name).groups()
        return int(h)/100, int(n), mode, int(a), int(b)
    master = {key(row['source']): float(row['lock_auc']) for row in rows(z,'master_table_resolution.csv')}
    assert len(master)==40
    data = defaultdict(dict)
    blocks = []
    count = 0
    worst = 0
    for f in z.namelist():
        if not f.endswith('trinity_per_seed.csv'): continue
        h,n,mode,a,b = key(f)
        trials = list(rows(z,f))
        curves = list(rows(z,f.replace('per_seed','summary')))
        lam = np.array([float(r['lambda_g']) for r in curves])
        assert len(lam)==14 and np.all(np.diff(lam)>0) and lam[0]==0 and lam[-1]==1
        assert len(trials)==len(lam)*(b-a+1)==2800
        count += len(trials)
        M = np.full((200,len(lam),5),np.nan)
        for r in trials:
            assert r['sample']==mode and int(r['steps'])==800 and float(r['align_deg'])==15
            seed=int(r['seed'])
            assert a<=seed<=b
            M[seed-a,list(lam).index(float(r['lambda_g']))]=[float(r[field]) for field in
                ('lock_frac','A4_traj','mean_dist_deg','mean_lock_run','max_lock_run')]
        assert np.isfinite(M).all()
        np.testing.assert_allclose(M[:,:,0].mean(0),[float(r['lock_mean']) for r in curves],atol=1e-14,rtol=0)
        auc=integral(M[:,:,0],lam)
        worst=max(worst,abs(auc.mean()-master[h,n,mode,a,b]))
        blocks.append(dict(height=h,n=n,mode=mode,first_seed=a,last_seed=b,lock_auc=auc.mean()))
        data[h,n,mode][a]=M
    assert worst<1e-14
    print('Lock rows, blocks, max deviation from chart table',count,len(blocks),worst)
    save('blocks.csv',blocks)
    curves={k:np.concatenate([v[0],v[200]]) for k,v in data.items()}
    out=[]
    for h,n in sorted({(h,n) for h,n,m in curves}):
        p,q=(curves[h,n,m] for m in ('position','heading'))
        row=dict(height=h,n=n)
        a,b=[integral(x[:,:,0],lam) for x in (p,q)]
        for name,u in [('position',a),('heading',b)]:
            means=u.reshape(2,200).mean(1)
            row[name]=u.mean()
            row[name+'_block_sd']=means.std(ddof=1)
        diff=b-a
        row.update(heading_minus_position=diff.mean(),paired_sd=diff.std(ddof=1),
            paired_se=diff.std(ddof=1)/20,heading_higher=int((diff>0).sum()),
            position_higher=int((diff<0).sum()),mean_abs_gap=np.abs(diff).mean(),
            paired_r=np.corrcoef(a,b)[0,1],same_lock_cells=int((p[:,:,0]==q[:,:,0]).sum()))
        for mode,s in zip(('position','heading'),(p,q)):
            row[mode+'_all_metrics_match_n104']=int(np.all(s==curves[h,104,mode],axis=2).sum())
        out.append(row)
        print('h, n',h,n, 'position %.10f heading %.10f' % (a.mean(),b.mean()),
              'paired mean abs gap %.6f' % np.abs(diff).mean(),
              'row matches 104',*[row[m+'_all_metrics_match_n104'] for m in ('position','heading')])
        if h==.75 and n==104:
            print('At plotted point',row)
            seed_rows=[dict(seed=i,position=x,heading=y,heading_minus_position=y-x) for i,(x,y) in enumerate(zip(a,b))]
            save('paired_075_104.csv',seed_rows)
            print('Extrema and seed 24',seed_rows[np.argmax(diff)],seed_rows[np.argmin(diff)],seed_rows[24])
            print('per coupling heading vs position',[(l,round(d,5)) for l,d in zip(lam,(q[:,:,0]-p[:,:,0]).mean(0))])
            save('by_coupling.csv',[dict(lambda_g=l,position=x,heading=y,heading_minus_position=y-x)
                for l,x,y in zip(lam,p[:,:,0].mean(0),q[:,:,0].mean(0))])
    save('lock.csv',out)
    print('Identical output sets, all 400 x 14 x 5 metrics')
    for mode in ('position','heading'):
        groups=[]
        for k in sorted(k for k in curves if k[2]==mode):
            g=next((g for g in groups if np.array_equal(curves[g[0]],curves[k])),None)
            if g is None: groups.append([k])
            else: g.append(k)
        print(mode, [[(h,n) for h,n,m in g] for g in groups])

def height_review(z):
    files=sorted(f for f in z.namelist() if f.endswith('/results.csv'))
    for f in files:
        r=list(rows(z,f))
        print(f,len(r),'ring columns', 'R4_mag' in r[0])
        if 'R4_mag' in r[0]: table=r
    def col(r,k): return float(r[k])
    print('Finite R4 by shape',[(s,sum(np.isfinite(col(r,'R4_mag')) for r in table if r['shape']==s))
        for s in ('pyramid','box')])
    p=[r for r in table if r['shape']=='pyramid' and np.isfinite(col(r,'R4_mag'))]
    assert all('conv=True' in r['solver'] for r in p)
    a=lambda k:np.array([col(r,k) for r in p])
    H,R,A,rot=a('height'),a('R4_mag'),a('A4'),a('rot_deg')
    D=R/np.maximum.reduce([a('R2_mag'),a('R6_mag'),a('R8_mag')])
    Z=R*np.exp(1j*np.deg2rad(a('R4_phase_deg')))
    U=R/a('ring_mean_mean')
    save('pyramids.csv',[dict(height=h,rotation=t,A4=x,R4=y,R4_relative=u,phase_deg=v,D4=d)
        for h,t,x,y,u,v,d in zip(H,rot,A,R,U,a('R4_phase_deg'),D)])
    for k in ['ring_p95_mean','G_roi_p95','A4']:
        print('R4 correlation',k,np.corrcoef(R,a(k))[0,1])
    for t in [0,45,None]:
        m=rot==t if t is not None else np.ones(len(R),bool)
        if t is not None:
            print('rot',t,'D4',D[m].round(4),'drops ending at',H[m][1:][np.diff(R[m])<0])
        m=m&(H>=.75)&(H<=1)
        slope,intercept=np.polyfit(H[m],np.log(R[m]),1)
        yhat=np.exp(intercept+slope*H[m])
        print('Fit',t,'A,B,R² linear',np.exp(intercept),slope,1-((R[m]-yhat)**2).sum()/((R[m]-R[m].mean())**2).sum())
    assert np.array_equal(H[rot==0],H[rot==45])
    x,y=Z[rot==0],Z[rot==45]
    # For a pure rigid rotation by pi/4, the m=4 phasor would change sign.
    dif=np.rad2deg(np.angle(y/x))
    common=np.abs((x+y)/2)
    contrast=np.abs((x-y)/2)
    print('Phase changes (deg)',dif.round(5),'odd/even', (contrast/common).round(5))
    save('turn.csv',[dict(height=h,R4_at_0=abs(i),R4_at_45=abs(j),phase_change_deg=d,
        common_magnitude=g,contrast_magnitude=c) for h,i,j,d,g,c in zip(H[rot==0],x,y,dif,common,contrast)])

def control():
    # A smooth radial test pattern in reference-cell units, unrelated to the solver.
    # All ideal nonconstant angular modes vanish. Compare the same five radii.
    phi=2*np.pi*np.arange(360)/360
    r=np.arange(6,15,2)[:,None]
    x,y=r*np.cos(phi),r*np.sin(phi)
    def field(x,y): return np.exp(-(x*x+y*y)/64.)
    out=[]
    for density in (1,2,4,8,16):
        i,j=np.floor(x*density-.5),np.floor(y*density-.5)
        a,b=x*density-.5-i,y*density-.5-j
        near=field((np.floor(x*density)+.5)/density,(np.floor(y*density)+.5)/density)
        linear=sum(field((i+di+.5)/density,(j+dj+.5)/density)*
            (a if di else 1-a)*(b if dj else 1-b) for di in (0,1) for dj in (0,1))
        for method,g in [('analytic',field(x,y)),('nearest',near),('bilinear',linear)]:
            m=g.mean(1)
            c=np.average((g*np.exp(-4j*phi)).mean(1),weights=m)
            out.append(dict(density=density,method=method,R4=abs(c),relative=abs(c)/m.mean(),
                phase_deg=np.degrees(np.angle(c)) if abs(c)>1e-12 else ''))
    print('Radial control',out[:3])
    save('radial_control.csv',out)

def rows(z,f):
    return csv.DictReader(io.StringIO(z.read(f).decode('utf-8-sig')))

if __name__=='__main__':
    with ZipFile(HERE/'originals'/'geometry_coupling_test_v2_fixed.zip') as archive:
        height_review(archive)
        lock_review(archive)
    control()
