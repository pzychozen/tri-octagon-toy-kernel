"""Explore the arrangement of B's three oscillator arrows. No receiver accumulator."""
from decode import *
mask=[schedule()[k] for k in range(7)]
b=load('B','Z')
gaps=[];scoreset=[];cases=[];traces={};carriers=[]
def center(y):
    q=y.copy()
    q.x*=np.exp(-1j*np.angle(q.x.sum(axis=-1)))[:,None]
    return q
def measure(tag,msg,y,x,q,src):
    key=tag+'_'+msg
    free_ref=q.copy()
    for _ in mask:free(free_ref)
    s,v,fit,score=summaries(x,y.c[:,0],tag,msg,reference=evolve(free_ref))
    gaps.extend(v);scoreset.extend(s)
    traces[key+'_fit']=fit
    traces[key+'_values']=x
    dt=x[-1,TEST,2]-x[-1,TEST,0]
    cases.append(dict(condition=tag,msg=msg,lag=256,med_phase=np.median(dt[:,5]),med_abs_phase=np.median(abs(dt[:,5])),
            max_relative_phase=abs(dt[:,9:]).max(),max_share=abs(dt[:,7:9]).max(),max_norm=abs(dt[:,0]).max(),
            max_h=abs(dt[:,2]).max(),max_v=abs(dt[:,3]).max(),above=int(sum(abs(dt[:,5])>FLOOR))))
def ablate(key,msg,y):
    for choice in ['whole','reset','norm','shape','phases','relative_phases','normalized','oscillators',
                   'shell','h','v','memory','no_phases','no_norm','swap','free_swap','shape_swap','shape_covariant',
                   'common_only','remove_common']:
        s=y.take(slice(CAL,CAL+128))
        if choice in ('common_only','remove_common'):
            angle=np.angle(s.x.sum(axis=-1))
            tilt=angle-angle[:,1:2]
            v=transplant(s,'reset') if choice=='common_only' else s.copy()
            v.x*=np.exp(1j*tilt*(1 if choice=='common_only' else -1))[...,None]
        else:v=transplant(s,choice)
        X=evolve(v,k=K[::-1] if choice in ('free_swap','shape_covariant') else K)
        if choice=='whole':full=X
        if choice=='reset':assert np.max(abs(X[:,:,2]-X[:,:,0]))==0
        if choice=='free_swap':
            assert np.max(abs(X[:,:,2,0]-full[:,:,2,0]))<1e-12
        for lag,d in zip(LAGS,X):
            p=d[:,2]-d[:,0]
            row=dict(condition=key,msg=msg,keep=choice,lag=lag)
            for i,field in enumerate(LABELS):
                row[field]=np.median(abs(p[:,i]))
            row['signed_phase']=np.median(p[:,5])
            row['largest']=abs(p).max()
            carriers.append(row)
for ma,msg in [('H','phase'),('I','phase'),('Z','norm')]:
    key=ma+'Z'
    src=send(load('A',ma),msg,7)
    aligned,act=write(b,src,mask,record=True)
    if ma=='H':ablate(key+'_aligned',msg,aligned)
    q=layout(b,.30)
    turned,acts=write(q,src,mask,record=True)
    xx=evolve(turned)
    measure(key+'_tilt',msg,turned,xx,q,src)
    ablate(key+'_tilt',msg,turned)
    # Reapply the same two numeric kicks, with no recalculation of donor or gate.
    # Mirror and center controls leave the delivered inputs unchanged.
    for tag,w in [('mirror',layout(b,-.30)),('straight',b),('fixed',center(q))]:
        y=replay(w,acts)
        x=evolve(y)
        if tag=='mirror':
            assert np.max(abs((xx[:,:,2,5]-xx[:,:,0,5])+(x[:,:,2,5]-x[:,:,0,5])))<1e-12
        if tag=='fixed':
            actual,_=write(w,src,mask)
            assert np.max(abs(actual.x-y.x))<1e-13
        measure(key+'_'+tag,msg,y,x,w,src)
    # Map the differential response across tilted configurations with matched forcing.
    # Read signed phase after 256 steps. Avoid labels in the intervention.
    for angle in [-.6,-.3,-.1,0,.1,.3,.6]:
        q=layout(b.take(slice(CAL,CAL+128)),angle)
        z=replay(q,acts[:,CAL:CAL+128])
        s=evolve(z,(0,256))
        for i,lag in enumerate((0,256)):
            dx=s[i,:,2]-s[i,:,0]
            traces[key+'_angle'+str(angle)+'_'+str(lag)]=dx
    print(key,msg,cases[-1],flush=True)
    save('layout_summary',cases);save('transplants',carriers);save('layout_scores',scoreset);save('layout_gaps',gaps)
np.savez_compressed('arrangements.npz',**traces)
