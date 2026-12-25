"""Independent common phase calibration. All arms have no B accumulator."""
from decode import *
# Corresponding tilt is applied before the first gated update. It preserves initial J.
r=np.random.default_rng(202643044)
za,zb=r.uniform(-1,1,(2,N))
jitter=r.normal(0,1,N)
Aclock=IDX%4
Bclock=IDX//4%4
b=prepare(np.zeros(N),Bclock,'B','Z')
rows=[];raw={}
for ma,msg in [('H','phase'),('I','phase'),('Z','norm')]:
    for clock in ['independent','matched']:
        # Independent offsets and the same counter on both sides in the matched case.
        ca=Aclock if clock=='independent' else Bclock
        q=prepare(za*.001,ca,'A',ma)
        src=send(q,msg,7)
        for delta in (0.,.3):
            y=layout(b,delta)
            z=write(y,src,[1]*7)[0]
            end=evolve(z,(256,))[0]
            phase=split(end)[:,:,5]
            tag=f'{ma}Z_{clock}_{delta}'
            raw[tag]=phase
            # The common B angle is a symmetry. Offsets can be applied after evolution.
            # Verify this numerically against an independent intervention before contact.
            rp=y.take(slice(0,24))
            rp.x*=np.exp(1j*.06*zb[:24,None])
            ext=write(rp,src[:,:24],[1]*7)[0]
            tmp=split(evolve(ext,(256,))[0])[:,:,5]
            assert np.max(abs(tmp-phase[:24]-.06*zb[:24,None]))<5e-14
            # B-only thresholds fixed on 256 clean preparations. No stored receiver state.
            c=(z.c[:,0]+256)%4
            mu=np.zeros_like(phase)
            w=np.zeros_like(phase)
            for i in range(4):
                pair=phase[(c==i)&~TEST].mean(axis=0)
                mu[c==i]=pair.mean()
                if abs(np.diff(pair)[0])>FLOOR:w[c==i]=np.sign(pair[1]-pair[0])
            for sd in (0.,1e-12,1e-11,1e-10,1e-9,1e-8,1e-7,1e-6,.01):
                sc=(phase-mu+sd*jitter[:,None])*w
                rows.append(dict(condition=ma+'Z',msg=msg,clock=clock,tilt=delta,lag=256,preparation_sd=sd,**evaluate(sc)))
save('registration',rows)
np.savez_compressed('registration.npz',za=za,zb=zb,jitter=jitter,**raw)
x=abs(load('B','Z').x[0])
M=np.diag(1+.05*(K-3*x*x)-.6)+.2*np.ones((3,3))
print('Radial multipliers',np.linalg.eigvalsh(M))
for row in rows:
    if row['tilt'] and row['preparation_sd'] in [0.,1e-10,1e-8]:print(row['condition'],row['clock'],row['preparation_sd'],row['accuracy'])
