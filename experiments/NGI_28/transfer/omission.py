"""One actual received letter after an intentional gate omission, NGI 27 laws."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import base64, zlib, csv, io, sys
from multiprocessing import Pool

HERE = Path(__file__).resolve().parent
PILOT = HERE.parents[1]/"NGI_27"/"pilot"
sys.path.insert(0,str(PILOT))
import clock27 as c

BASES = (427100,447100)
SIGNS = (-1,1)
PINS = (-1,0,1,2)


def load():
    if BASES[0] in c.SEEDS:
        return
    raw = zlib.decompress(base64.b64decode((PILOT/"fresh.b64").read_bytes()))
    assert len(raw)==512*c.N
    c.SEEDS.extend(s for b in BASES for s in range(b,b+256))
    c.DATA += raw


def emit(q, u, aim):
    # -1 is silent, whether a closed upper pin or no attempted lower send.
    if u<0:
        return q,-1
    q = -q if aim==u else q
    return q,(u-q)%3


def hear(letter,mask):
    return letter if letter>=0 and mask>>letter & 1 else -1


@lru_cache(None)
def posterior(prior,aim,mask,heard):
    candidates = {s for q in prior for u in PINS
                  for s,k in (emit(q,u,aim),) if hear(k,mask)==heard}
    return tuple(sorted(candidates))


def live_only(prior,aim,heard):
    return int(heard>=0 and len(prior)==1 and heard==(aim-prior[0])%3)


def logic_check():
    for aim,mask,obs in product(range(3),range(8),PINS):
        if obs!=hear(obs,mask):
            continue
        for prior in [(-1,), (1,), SIGNS]:
            normal = posterior(prior,aim,mask,obs)
            held = posterior(prior,-1,mask,obs)
            assert held==prior
            assert live_only(prior,aim,obs)==(not normal)
        assert posterior(SIGNS,aim,mask,obs)==SIGNS
        assert posterior(SIGNS,-1,mask,obs)==SIGNS


def read_one(L,R,H,b,D,t):
    """Only locally available arrays. H stops immediately after the disputed letter."""
    assert len(L)==len(R)==len(H)==t+2*D+1
    possible=(1,)
    planned={}
    pole=1
    last=paid=-100000
    word=7
    for now in range(b,len(H),2):
        if now>=2*D+b:
            g=planned[now-2*D]
            if now==t+2*D:
                assert g>=0
                return eligible,possible,live_only(possible,g,H[now])
            possible=posterior(possible,g,R[now],H[now])
            assert possible
        if now>t:
            continue
        if H[now]>=0:
            last=now
            if L[now]==H[now]:
                pole=-pole
            for i,delay in enumerate((18,19,20)):
                if now<2*delay or L[now-2*delay]<0:
                    word &= ~(1<<i)
        launch=L[now]>=0 and now-last<=24
        if not launch and L[now]>=0 and now-paid>=48 and word:
            launch=True
            paid=now
        planned[now]=(L[now]-pole)%3 if launch else -1
        if now==t:
            eligible=len(possible)==1
    raise AssertionError("missing decision")


def score_one(seed,D,b,cal,L,R,allowed,u):
    # Complete unmodified path as donor. Non-null donor selects the lower
    # NGI 27 actor. Flags never read it in the always-live branch.
    args = L,R,[0]*c.N,u,allowed,D,b
    signs,out,received,_,_,_ = c.run(*args,1,(),False)
    prior = (1,)
    sign_at_hearing = {}
    p = 1
    last = paid = -100000
    word = 7
    launch_seen = False
    for t in range(b,c.N-2*D-2,2):
        j = L[t]
        # Every prefix before this omission is common to both experiments.
        incoming = received[t]
        if incoming>=0:
            last = t
            word &= allowed[t]
            if incoming==j:
                p=-p
        # This is the last admissibility update already heard when deciding.
        can_probe = len(sign_at_hearing.get(t,(1,)))==1
        ordinary = j>=0 and t-last<=24
        planned = ordinary
        if j>=0 and not ordinary and t-paid>=48 and word:
            planned=True
            paid=t
        aim = (j-p)%3 if planned else -1
        m,back=t+D,t+2*D
        q=signs[m-2] if t>=2 else 1
        assert q in prior and emit(q,u[m],aim)==(signs[m],out[m])
        # Independent one-shot alternatives. At back we can already use
        # all earlier hearings even though not all were available at t.
        for when,eligible in (("first",planned and not launch_seen),
                              ("later",t>=300 and ordinary)):
            if not eligible:
                continue
            replay = received[back]
            live = hear(emit(q,u[m],-1)[1],R[back])
            assert replay==hear(out[m],R[back])
            yes = live_only(prior,aim,live)
            wrong = live_only(prior,aim,replay)
            assert not wrong
            assert not yes or (u[m]==aim and replay!=live)
            assert not live_only(SIGNS,aim,live)
            assert not yes or can_probe
            # Rerun a literal chronological reader in each alternative. Only
            # the last letter can differ in the prefix ending exactly at back.
            for letter,verdict in ((live,yes),(replay,wrong)):
                local=received[:back]+[letter]
                actual=read_one(L[:back+1],R[:back+1],local,b,D,t)
                assert actual==(can_probe,prior,verdict)
            yield dict(seed=seed,D=D,parity=b,calendar=cal,probe=when,tick=t,aim=aim,
                       heard_live=live,heard_replay=replay,probe_now=int(can_probe),
                       known=int(len(prior)==1),inferred_sign=sum(prior),
                       would_flip=int(u[m]==aim),changed=int(live!=replay),live=yes,
                       false_live=wrong,oracle=live_only((q,),aim,live),
                       wrong_sign=live_only(tuple(-s for s in prior),aim,replay),
                       wrong_lag=live_only(prior,aim,received[back+2]))
            if when=="later":
                return
        launch_seen |= planned
        prior=posterior(prior,aim,R[back],received[back])
        sign_at_hearing[back]=prior
        assert signs[m] in prior


def trial(seed):
    load()
    L,R,U,_,free,allowed = c.world(seed,0)
    rows=[]
    for D,b in product((18,19,20),(0,1)):
        paired=[-1]*c.N
        for m in range((D+b)%2,c.N,2):
            if c.coin(seed,D,b,m,0)>=.25:
                paired[m]=U[m]
        for cal,u in (("paired",paired),("free",free)):
            rows.extend(score_one(seed,D,b,cal,L,R,allowed,u))
    return rows


def check(name,rows):
    stream = io.StringIO()
    w=csv.DictWriter(stream,fieldnames=rows[0],lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    target=HERE/(name+".csv")
    if "--write" in sys.argv:
        target.write_text(stream.getvalue(),encoding="utf8",newline="\n")
    else:
        assert stream.getvalue()==target.read_text(encoding="utf8"),name


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    logic_check()
    with Pool(5) as pool:
        rows=[r for a in pool.map(trial,[s for b in BASES for s in range(b,b+256)],chunksize=4) for r in a]
    keys=("probe_now","known","would_flip","changed","live","false_live","oracle","wrong_sign","wrong_lag")
    groups=[]
    for base,probe,cal in product(BASES,("first","later"),("all","paired","free")):
        g=[r for r in rows if base<=r["seed"]<base+256 and r["probe"]==probe and cal in ("all",r["calendar"])]
        groups.append(dict(base=base,probe=probe,calendar=cal,scheduled=3072 if cal=="all" else 1536,
                           eligible=len(g),pairs=len({r["seed"] for r in g}),
                           pairs_live=len({r["seed"] for r in g if r["live"]}),
                           **{k:sum(r[k] for r in g) for k in keys}))
        if cal=="all":
            print(groups[-1])
    check("episodes",rows)
    check("summary",groups)


if __name__=="__main__":
    main()
