"""Python 3.10+. Standalone exact sector replay. No external dependencies."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import csv, sys

def steps(w):
    k=0
    states=[0]
    lines=[]
    a=b=s=0
    stack=[]
    for letter in w:
        e=int(letter=='E')
        j=k+(1 if k%2==e else -1)
        lines.append(max(k,j)%6)
        k=j
        states.append(k)
        if e:b^=a
        else:a^=1
        s=(e-s)%5
        if stack and stack[-1]==letter: stack.pop()
        else: stack.append(letter)
    assert len(stack)==abs(k)
    assert k%12==0
    assert b==(k//12)%2 and s==(k//12)%5
    if abs(k)<=24:assert min(s,5-s)==abs(k)//12
    return tuple(lines.count(i) for i in range(6)),k//12,b,min(s,5-s),states

@cache
def paths(k=0,remaining=(4,)*6):
    """Count all label strings in the lifted walk, fixing the starting sector."""
    if not any(remaining):
        assert k%12==0
        return Counter({k//12:1})
    total=Counter()
    for j in (k-1,k+1):
        i=max(k,j)%6
        if remaining[i]:
            q=list(remaining)
            q[i]-=1
            total.update(paths(j,tuple(q)))
    return total

def all_words(k=0,remaining=(4,)*6):
    if not any(remaining):
        yield ''
        return
    for j in (k-1,k+1):
        i=max(k,j)%6
        if remaining[i]:
            q=list(remaining)
            q[i]-=1
            for suffix in all_words(j,tuple(q)):
                yield 'ME'[(i+1)%2]+suffix

def published(root):
    schedules=defaultdict(list)
    with (root/'progress.csv').open(newline='') as f:
        for r in csv.DictReader(f):
            schedules[int(r['spread_millionths'])].append('E' if r['test'].startswith('eq') else 'M')
    start=defaultdict(list)
    with (root/'side_events.csv').open(newline='') as f:
        for r in csv.DictReader(f):
            start[r['orbit'],r['path']].append((int(r['tick']),r['piece'],int(r['m'])/2**int(r['n']),'E' if r['test'].startswith('eq') else 'M'))
    assert sum(map(len,start.values()))==194
    for key,n in [(('3A','chord'),1),(('3A','stages'),1),(('3B','chord'),0),(('3B','stages'),3),(('4','chord'),1),(('4','stages'),1)]:
        w=''.join(r[-1] for r in sorted(start[key]))
        assert abs(steps(w)[1])==n
        print(key,len(w),12*n)
    for key,n in [(0,3),(36000,3),(36608,3),(36609,2),(37000,2)]:
        w=''.join(schedules[key])
        assert abs(steps(w)[1])==n
        print(key,len(w),12*n)
    print('Published tables passed')

F='ME'*3
H=F[::-1]
def run():
    for word,n in [(F+F+H+H,0),(F+F+F+H,1),(F*4,2)]:
        h,m,p,a,_=steps(word)
        assert h==(4,)*6 and a==m==n and p==n%2
        print(word,h,m,p,a)
    print('signed winding counts with four of each line',sorted(paths().items()))
    seen=Counter()
    for w in all_words():
        h,m,p,a,_=steps(w)
        assert h==(4,)*6 and a==abs(m)
        seen[m]+=1
    assert seen==paths() and sum(seen.values())==11662
    for w in (F*2,F*4,F*6):
        print('net turns, exchange bit, five-state magnitude',steps(w)[1:4])
    count=0
    for t in product(range(4),repeat=4):
        x=0
        s=[0]
        for _ in range(12):
            x=t[x]
            s.append(x)
        assert len({s[0],s[6],s[12]})<3
        count+=1
    print('four-state pair maps excluded',count)
    arith={(1+8*i)*(1+8*j) for i in range(1,16) for j in range(i,16) if (1+8*i)*(1+8*j)<=33**2}
    assert len(arith)==24 and sum(v<=25**2 for v in arith)==12
    split=Counter(((v-1)//8)%2 for v in arith)
    assert split=={0:13,1:11}
    print('residue split at 8',split)
    if len(sys.argv)>1:published(Path(sys.argv[1]))
    print('PASS')
if __name__=='__main__':run()
