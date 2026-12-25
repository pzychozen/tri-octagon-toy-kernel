from decode import *
a={m:load('A',m) for m in MODES}
b={m:load('B',m) for m in MODES}
base=schedule()
assert [k for k in range(-10,8) if base[k]]==list(range(7))
mask=np.array([base[k] for k in range(7)])
rows=[];gaps=[];channels=[];records={};shuffles=[];durations=[]
def add(key,msg,y,x,ref=None):
    r,v,fit,score=summaries(x,y.c[:,0],key,msg,reference=ref)
    rows.extend(r);gaps.extend(v)
    records[key+'_'+msg]=x
    records[key+'_'+msg+'_fit']=fit
    records[key+'_'+msg+'_projected']=score
    return fit
def evaluate_routes(q,tape,act,y,key,msg):
    # Tests on signs of unrelated histories (matched input distribution, random labels).
    direct=replay(q,act)
    assert all(np.array_equal(getattr(direct,i),getattr(y,i)) for i in 'xhvmc')
    diff=abs(tape[:,TEST,2]-tape[:,TEST,0])
    d=abs(act[:,TEST,2]-act[:,TEST,0])
    j=abs(split(y.fields())[TEST,1]-split(y.fields())[TEST,0]).max(axis=-1)
    channels.append(dict(condition=key,msg=msg,max_drho=diff[:,:,0].max(),max_dp=diff[:,:,1].max(),
        median_peak_drho=np.median(diff[:,:,0].max(axis=0)),median_peak_dp=np.median(diff[:,:,1].max(axis=0)),
        median_peak_gain=np.median(d[:,:,0].max(axis=0)),median_peak_force=np.median(d[:,:,1].max(axis=0)),
        received=int(sum(j>FLOOR)),failed_input=int(sum(diff.max(axis=(0,2))<=FLOOR)),replay_max=0))
    if key in ('HZ','ZZ','IZ'):
        shuffled=tape.copy()
        ix=np.arange(N)
        # No crossing calibration/test boundary. Receiver and new source counters are matched.
        for part in (IDX[:CAL],IDX[CAL:]):ix[part]=np.roll(part,16)
        shuffled=shuffled[:,ix,:,:]
        # Exactly half reversed at each pair of clock residues.
        flip=np.zeros(N,bool)
        for j in range(16):
            for idx in (IDX[:CAL],IDX[CAL:]):
                z=idx[idx%16==j]
                flip[rng.permutation(z)[:len(z)//2]]=True
        shuffled[:,flip]=shuffled[:,flip,::-1,:]
        z=write(q,shuffled,mask)[0]
        return evolve(z)
def frozen(key,msg,q,x,fit):
    for lag,v,f in zip(LAGS,x,fit):
        shuffles.append(dict(control=key,msg=msg,lag=lag,**evaluate(scores(split(v),q.c[:,0]+lag,f))))
for msg in ['phase','norm']:
    for ma in MODES:
        src=send(a[ma],msg,7)
        records['source_'+ma+'_'+msg]=src
        for mb in MODES:
            key=ma+mb
            q=b[mb]
            y,act=write(q,src,mask,record=True)
            records[key+'_'+msg+'_inputs']=act
            ctrl=evaluate_routes(q,src,act,y,key,msg)
            x=evolve(y)
            saved=q.copy()
            for _ in mask:free(saved)
            fit=add(key,msg,y,x,evolve(saved))
            if ctrl is not None:frozen(key+'_shuffled',msg,y,ctrl,fit)
            if key=='HZ':
                for case in ['gain','spring','blocked','closed78','open','pose28.5','pose31.5']:
                    bits={'blocked':np.zeros(7),'closed78':[schedule('base',.78)[j] for j in range(7)],
                          'open':np.ones(7)}.get(case,mask)
                    if case.startswith('pose'):bits=list(schedule(case).values())
                    z,ff=write(q,src,bits,case,True)
                    xx=evolve(z)
                    if case in ('open','pose28.5','pose31.5'):
                        assert np.array_equal(xx,x) and np.array_equal(ff,act)
                    if case in ('blocked','closed78'):
                        assert not ff.any() and np.array_equal(xx[:,:,2],xx[:,:,0])
                    frozen(case,msg,z,xx,fit)
                    if case in ('gain','spring'):add(case,msg,z,xx)
                # Exact replay of both physical kicks, under any pose or no geometry.
                assert np.array_equal(x,evolve(replay(q,act)))
            print(msg,key,channels[-1]['received'],flush=True)
save('scores',rows);save('separations',gaps);save('write_check',channels);save('controls',shuffles)
np.savez_compressed('trials.npz',**records,lags=LAGS,fields=LABELS,signs=SIGNS)
# Changing angular speed varies count. One 30 degree offset is 60 ticks.
# In the extended window A turns at -60. Only the early mask can pass at that instant.
for msg in ['phase','norm']:
    for ma in 'HZ':
        q=b['Z']
        def run_timing(label,src,bits):
            z,act=write(q,src,bits,record=True)
            x=evolve(z)
            for k,t in enumerate(LAGS):
                for ca in range(4):
                    ii=TEST&(a[ma].c%4==ca)
                    dx=abs(x[k,ii,2]-x[k,ii,0])
                    inp=abs(act[:,ii,2]-act[:,ii,0])
                    durations.append(dict(A=ma,msg=msg,window=label,updates=len(bits),active=int(sum(bits)),A_start_mod4=ca,
                        lag=t,med_gain_l1=np.median(inp[:,:,0].sum(axis=0)),med_force_l1=np.median(inp[:,:,1].sum(axis=0)),
                        norm=np.median(dx[:,0]),ratio=np.median(dx[:,1]),h=np.median(dx[:,2]),v=np.median(dx[:,3]),
                        received_pairs=int((dx.max(axis=1)>FLOOR).sum())))
        for n in (1,3,7,14,28,64):
            bits=schedule('w'+str(n))
            assert not bits[-1] and not bits[n] and sum(bits.values())==n
            run_timing('w'+str(n),send(a[ma],msg,n),[bits[k] for k in range(n)])
        src=send(a[ma],msg,67)
        for label,bits in [('late',[base[k] for k in range(-60,7)]),('early',[base[k] if k<=6 else 0 for k in range(67)]),
                           ('continuous',[1]*67),('none',[0]*67)]:
            run_timing(label,src,bits)
save('timing',durations)
