"""Rebuild the actual ledger for the six branches. No counterpart reaches the policy."""
from pathlib import Path
import csv,sys
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'pilot'))
import clock27 as c

def verify(name,rows):
    path=ROOT/(name+'.csv')
    import io
    s=io.StringIO()
    w=csv.DictWriter(s,fieldnames=rows[0],lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    if '--write' in sys.argv: path.write_text(s.getvalue(),encoding='utf-8',newline='\n')
    else: assert path.read_text(encoding='utf-8')==s.getvalue(), name

def ledger():
    L,R,U,_,_,allowed=c.world(275193,13)
    D=19
    u=[-1]*c.N
    for m in range(0,c.N,2):
        if c.coin(275206,D,1,m,0)>=.25: u[m]=U[m]
    # Reconstruct the lower decisions separately to identify the precise remote
    # event. Do not infer live turns from sign differences during playback.
    out={}
    probes=[]
    for k in [369,498,499]:
        F=([0]*k+[1]*(866-k)+[i%2 for i in range(10) for _ in range(500)])[:c.N]
        args=L,R,F,u,allowed,D,1
        donor=c.run(*args,0)
        for action in [0,1]:
            # Separate intervention on the ordinary lower controller. Keep the
            # hearing mask, pin, deadline, hidden schedule and donor unchanged.
            for probe in ('normal','omit479','mute347'):
                p=q=1
                old=toll=points=0
                mask=7
                last=paid=-100000
                offer=None
                back=[(u[m]-1)%3 if m<D and u[m]>=0 else -1 for m in range(c.N)]
                signs=[0]*c.N
                arrivals=[-1]*c.N
                for t in range(1,c.N,2):
                    d=back[t-D] if t>=D else -1
                    if d>=0 and (R[t]>>d)&1:
                        arrivals[t]=d
                        last=t
                        mask &= allowed[t]
                        if d==L[t]:p=-p
                    aim=(L[t]-p)%3
                    send=L[t]>=0 and t-last<=24
                    if L[t]>=0 and not send and t-paid>=48:
                        if mask:send=True
                        elif offer is None:
                            offer=(t,aim)
                            send=bool(action)
                        if send and not (probe=='mute347' and t>=347):
                            paid=t
                            toll+=2
                    if t==479:
                        prior_send=send
                        assert send and t-last<=24 or probe=='mute347'
                    if (probe=='omit479' and t==479) or (probe=='mute347' and t>=347):
                        # mute347 is a complete transmitter clamp. No supplier costs.
                        send=False
                    toll+=send
                    m=t+D
                    if m>=c.N:continue
                    if m==498: old=q
                    if F[m]:
                        q,back[m]=donor[0][m],donor[1][m]
                    elif u[m]>=0:
                        flip=send and aim==u[m]
                        if flip:q=-q
                        j=back[m]=(u[m]-q)%3
                        points+=int(flip and m+D<c.N and (R[m+D]>>j)&1)
                    signs[m]=q
                if probe=='normal':
                    assert (signs,back,arrivals,offer,points,toll)==c.run(*args,1,donor,action)
                if action==0 or probe!='mute347':
                    probes.append(dict(k=k,retry=action,probe=probe,would_send479=int(prior_send),prior=old,
                        after=signs[498],letter=back[498],heard=arrivals[517],points=points,fee100=toll))
            result=c.run(*args,1,donor,action)
            signs,letters,heard,offer,score,bill=result
            assert offer==(347,1)
            p=q=1
            last=paid=-100000
            mask=7
            total=charged=0
            events={}
            for t in range(1,c.N,2):
                d=heard[t]
                if d>=0:
                    last=t
                    mask &= allowed[t]
                    if d==L[t]: p=-p
                aim=(L[t]-p)%3
                ordinary=L[t]>=0 and t-last<=24
                extra=L[t]>=0 and not ordinary and t-paid>=48 and (mask!=0 or (t==347 and action==1))
                if extra: paid=t
                send=ordinary or extra
                charged+=int(send)+2*int(extra)
                m=t+D
                if m>=c.N: continue
                live=F[m]==0
                hit=live and send and aim==u[m]
                prev=q
                if not live: q=donor[0][m]
                if hit:q=-q
                assert q==signs[m]
                if live:assert letters[m]==((u[m]-q)%3 if u[m]>=0 else -1)
                credit=hit and m+D<c.N and heard[m+D]!=-1
                total+=credit
                if m in (366,498):
                    events[m]=[int(send),int(live),prev,q,int(hit),int(credit),letters[m],heard[m+D]]
            assert (total,charged)==(score,bill)
            out[k,action]=(result,events)
    for a in [0,1]:
        x,y=[out[k,a][0] for k in (498,499)]
        assert x[:4]==y[:4] and x[5]==y[5]
        assert out[498,a][1][498][4]==0 and out[499,a][1][498][4]==1-a
        assert all(out[k,a][1][366][4]==a for k in (369,498,499))
    assert [out[k,a][0][4] for k,a in out]==[171,173,174,174,175,174]
    assert [x['heard'] for x in probes if x['probe']=='omit479']==[2,2,2,2,0,2]
    assert [x['points'] for x in probes if x['probe']=='omit479']==[171,173,174,174,172,174]
    assert [x['heard'] for x in probes if x['probe']=='mute347']==[2,2,0]
    verify('probe',probes)
    return out

if __name__=='__main__':
    rows=[]
    for (k,a),(r,ev) in ledger().items():
        for m,(send,live,old,new,hit,credit,d,heard) in ev.items():
            rows.append(dict(playback=k,retry=a,tick=m,lower_sent=send,live=live,prior=old,after=new,
                live_turn=hit,point=credit,outgoing=d,heard=heard,points=r[4],fee100=r[5]))
    verify('witness',rows)
    print((ROOT/'witness.csv').read_text())
