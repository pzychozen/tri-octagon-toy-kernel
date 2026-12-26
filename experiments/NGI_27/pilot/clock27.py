import base64, zlib
from collections import Counter
from itertools import product

N = 5000
SEEDS = [115100, *range(275100, 275228)]

def coin(seed, D, b, t, a):
    mask = (1 << 32) - 1
    x = (seed*0x9e3779b1 ^ (t+1)*0x85ebca6b ^
         (D+19*b)*0x31b6ce77 ^ (a+3)*0x6c8e9cf5) & mask
    x = (x ^ (x >> 16))*0x7feb352d & mask
    x = (x ^ (x >> 15))*0x846ca68b & mask
    return (x ^ (x >> 16))/2**32

def world(seed, salt):
    # Each byte is (lower + 1) + 4*reach + 32*(upper + 1).
    i = SEEDS.index(seed)*N
    z = DATA[i:i+N]
    L, R, U = [((x & 3)-1) for x in z], [(x >> 2) & 7 for x in z], [(x >> 5)-1 for x in z]
    # Salt zero exactly reproduces the original pseudorandom calendar.
    ext = lambda t,a: coin(seed+10000+salt,0,0,t,a)
    F = []
    v = 0
    while len(F)<N:
        F.extend([v]*(300+int(401*ext(len(F),83))))
        v ^= 1
    free = [-1]*N
    t = int(ext(0,77)<.5)
    while t<N:
        if ext(t,75)>=.25:
            free[t] = U[t]
        r = ext(t,76)
        t += 1 if r<.08 else 2 if r<.92 else 3
    allowed = [sum(1<<i for i,d in enumerate((18,19,20)) if t>=2*d and L[t-2*d]>=0)
               for t in range(N)]
    return L, R, U, F, free, allowed

def run(L, R, F, U, allowed, D, b, mode, donor=None, retry=False, edit=False, repair=False):
    # Simulator and grader share a process. The local policy reads j, d, t and its own past only.
    sent_back = [-1]*N
    signs = [0]*N
    heard = [-1]*N
    for m in range(D):
        if U[m]>=0:
            sent_back[m] = (U[m]-1)%3
    p = q = 1
    word = 7
    last = paid = -100000
    bill = points = 0
    offer = None
    for t in range(b,N,2):
        j = L[t]
        d = sent_back[t-D] if t>=D else -1
        if d>=0 and (R[t] >> d)&1:
            last = t
            word &= allowed[t]
            heard[t] = d
            if d==j:
                p = -p
            if repair and t==1293:
                assert edit and j==0 and d==2
                p = -p
        aim = (j-p)%3
        send = j>=0 and (donor is None or t-last<=24)
        if j>=0 and not send and t-paid>=48:
            if word:
                send = True
            elif offer is None:
                offer = (t, aim)
                send = retry
            if send:
                paid = t
                bill += 2
        bill += int(send)
        # Upper actor, fixed recording and evaluator below. Nothing here goes to the decision.
        m, back = t+D, t+2*D
        if m>=N:
            continue
        u = U[m]
        if donor is not None and F[m]==mode:
            q, sent_back[m] = donor[0][m], donor[1][m]
            if edit and m==1273:
                assert sent_back[m]==0
                sent_back[m]=2
        elif u>=0:
            turned = send and aim==u
            if turned:
                q = -q
            k = sent_back[m] = (u-q)%3
            if turned and back<N and (R[back]>>k)&1:
                points += 1
        signs[m] = q
    return signs, sent_back, heard, offer, points, bill

def trials(seed, salt=0):
    L,R,U,F,free,allowed = world(seed,salt)
    configs = [(20,1,'free')] if seed==115100 else product((18,19,20),(0,1),('paired','free'))
    for D,b,cal in configs:
        exits = free
        if cal=='paired':
            exits = [-1]*N
            for m in range((D+b)%2,N,2):
                if coin(seed+salt,D,b,m,0)>=.25:
                    exits[m] = U[m]
        args = L,R,F,exits,allowed,D,b
        donor = run(*args,0)
        for mode in ([0] if seed==115100 else [0,1]):
            for edit,repair in ([(0,0),(1,0),(1,1)] if seed==115100 else [(0,0)]):
                hold = run(*args,mode,donor,False,edit,repair)
                if hold[3] is None:
                    continue
                send = run(*args,mode,donor,True,edit,repair)
                assert hold[3]==send[3]
                t,aim = hold[3]
                m,back = t+D,t+2*D
                if m>=N: group = 'late'
                elif F[m]==mode: group = 'playback'
                elif exits[m]<0: group = 'closed'
                elif exits[m]!=aim: group = 'different pin'
                elif back<N and send[2][back]>=0: group = 'hit'
                else: group = 'miss'
                gain = send[4]-hold[4]
                net = 100*gain - (send[5]-hold[5])
                if group not in ('hit','miss'):
                    assert hold[:3]==send[:3] and (gain,net)==(0,-3)
                else:
                    assert hold[0][m]!=send[0][m]
                if group in ('hit','miss'):
                    # At tick m only, replace the live rule with the existing donor.
                    alt = F[:]
                    alt[m] = mode
                    twin = L,R,alt,exits,allowed,D,b
                    a = run(*twin,mode,donor,False,edit,repair)
                    z = run(*twin,mode,donor,True,edit,repair)
                    same = int(donor[0][m]==send[0][m])
                    original = (hold,send)[same]
                    copy = (a,z)[same]
                    assert original[:4]==copy[:4] and original[5]==copy[5]
                    assert original[4]-copy[4]==int(same and group=='hit')
                    assert a[:4]==z[:4] and a[4]==z[4] and z[5]-a[5]==3
                else:
                    same = None
                yield (seed,D,b,cal,mode,t,group,hold[4],send[4],gain,net,same)

def twins():
    L,R,U,F,free,allowed = world(275204,0)
    assert F[633:635]==[0,1] and F[937:939]==[1,0]
    # Only hidden tick 380 differs. Mode 1 means live on flag 0.
    def fork(boundary):
        flags = [0]*boundary+[1]*(938-boundary)+F[938:]
        args = L,R,flags,free,allowed,18,0
        donor = run(*args,0)
        return [run(*args,1,donor,r) for r in (False,True)]
    a,b = fork(380)
    c,d = fork(381)
    assert a==c and a[3]==(362,1)
    assert [r[4:] for r in (a,b,c,d)]==[(16,1132),(16,1135),(16,1132),(72,1135)]
    assert next(i for i in range(N) if b[2][i]!=d[2][i])==398
    print('Boundary 380 vs 381, productive count and cost in hundredths',
          [r[4:] for r in (a,b,c,d)])
    return a,b,c,d

def audit():
    twins()
    demo = list(trials(115100))
    assert [r[7:10] for r in demo]==[(30,100,70),(103,27,-76),(30,100,70)]
    rows = [r for s in SEEDS[1:] for r in trials(s)]
    counts = Counter(r[6] for r in rows)
    print('Eligible',len(rows),'across',len(set(r[0] for r in rows)),'pairs')
    for group,n in sorted(counts.items()):
        block = [r for r in rows if r[6]==group]
        print(group,n,sum(r[9] for r in block),sum(r[10] for r in block)/100)
    assert counts=={'playback':343,'closed':215,'different pin':110,'hit':20,'miss':9}
    assert (sum(r[9] for r in rows),sum(r[10] for r in rows))==(2,-1873)
    print('Single-letter replay', [r[7:10] for r in demo])
    print('Matched choice in the one-tick intervention',
          Counter(r[11] for r in rows if r[11] is not None))
    assert [r[11] for r in rows].count(1)==20 and [r[11] for r in rows].count(0)==9
    assert sum(r[11]==1 and r[6]=='hit' for r in rows)==12
    return rows

DATA = zlib.decompress(base64.b64decode("""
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
bf4/6cxuKQ==
"""))
assert len(DATA)==len(SEEDS)*N
if __name__=='__main__':
    rows = audit()
