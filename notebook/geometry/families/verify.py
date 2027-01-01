"""Exact secondary checks for the two-family sector study. Python 3.10+."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb, gcd
from pathlib import Path
import csv

BASE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O")


def count(r, w):
    """Number of rooted walks for 2r uses of each of six lines."""
    assert r > 0 and abs(w) <= r
    p, q = r+w, r-w
    trees = sum(p**i*q**(5-i) for i in range(6))
    num = comb(2*r, p)**6 * trees
    assert num % (2*r)**5 == 0
    return num // (2*r)**5


def tours(k, counts, left, boundaries=()):
    if not left:
        assert k % 12 == 0
        yield k//12, boundaries
        return
    for sign in (1,-1):
        boundary = k if sign == 1 else k-1
        line = boundary % 6
        if counts[line]:
            counts[line] -= 1
            yield from tours(k+sign, counts, left-1, boundaries+(boundary % 24,))
            counts[line] += 1


def remaining(word):
    stack = []
    for e in word:
        if stack and stack[-1] == e:
            stack.pop()
        else:
            stack.append(e)
    return len(stack)


def gain_check():
    groups = Counter()
    for colors in product((0,1),repeat=6):
        jump = 2 * (sum(colors[::2])-sum(colors[1::2]))
        groups[abs(jump)] += 1
        assert (abs(jump)==6) == all(colors[i]!=colors[i-1] for i in range(6))
        shifts = [colors[i:]+colors[:i] for i in range(6)]
        assert (jump==0) == any(s == s[::-1] for s in shifts)
        for shift in shifts:
            assert remaining(shift*2) == 2*abs(jump)
    assert groups == {0:20,2:30,4:12,6:2}
    print("Number of colorings by surviving length per turn",
          {2*j:groups[j] for j in sorted(groups)})


def read(word, p):
    s = 0
    for letter in word:
        s = (int(letter=='E') - s) % p
    return s


def demand(b):
    if b < 2:
        return (1,4)[b]
    return 2*b+1 if (2*b+1)%3 else 2*b+3


def backed(b):
    """Same starting letter and line quotas, different magnitudes."""
    k = 3*(b+1)
    for n in range(-b,b+1):
        yield 'ME'*(k+3*n)+'EM'*(k-3*n), n


def period_check():
    for b in range(1,51):
        p = demand(b)
        assert p == min(n for n in range(1,p+1) if n//gcd(6,n) >= 2*b)
        table = {}
        for word,n in backed(b):
            state = read(word,p)
            assert state == 6*n%p and table.setdefault(state,abs(n)) == abs(n)
    print("Checked reflection readers for bounds 1 to 50")


def main():
    for line in (BASE/'source/SHA256SUMS').read_text().splitlines():
        expected, path = line.split('  ',1)
        assert sha256((BASE/'source'/path).read_bytes()).hexdigest()==expected
    gain_check()
    period_check()
    for r in range(1,9):
        print("2r =",2*r,"counts",[count(r,w) for w in range(-r,r+1)])
    totals = Counter()
    words = set()
    for w,marks in tours(0,[4]*6,24):
        word = ''.join('ME'[i%2] for i in marks)
        assert word not in words
        words.add(word)
        assert 6*w == word[::2].count('M')-word[1::2].count('M')
        assert remaining(word)==12*abs(w)
        assert (len(set(marks))==24)==(abs(w)==2)
        assert read(word,5)==w%5
        totals[w]+=1
    assert totals == {w:count(2,w) for w in range(-2,3)}
    print(len(words),"distinct words, two full 24-mark tours")
    schedules = {}
    with (BASE.parent/"zeros/progress.csv").open(newline="") as stream:
        for row in csv.DictReader(stream):
            d = int(row["spread_millionths"])
            schedules[d] = schedules.get(d,"")+("E" if row["test"].startswith("eq") else "M")
    for d,w in zip([0,36000,36608,36609,37000],[-3,-3,-3,-2,-2],strict=True):
        word = schedules[d]
        s = read(word,5)
        assert remaining(word)==12*abs(w)
        assert s == (-w)%5 and min(s,5-s)==2
        assert read(word,7)==(-6*w)%7
    print("Five schedule words passed. The 5-state output is 2 in all five cases.")


if __name__ == "__main__":
    main()
