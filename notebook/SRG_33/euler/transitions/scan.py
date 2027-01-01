"""Python 3.9+, standard library. Run python -B scan.py with assertions enabled.

Enumerate all unordered nonunit splits through the inverse-residue candidate.
Compute each first event independently, using exact arithmetic for all filters.
The two generated files are deterministic. Decimal values are display only.
"""
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Enable assertions")
getcontext().prec = 50
base = Path(__file__).resolve().parent
steps = range(3, 1001)
ref = 322


def compare(a, b, r):
    """Sign of sqrt(a) - sqrt(b) - r for nonnegative integers a,b and rational r."""
    if r < 0:
        return -compare(b, a, -r)
    z = a - b - r*r
    if z < 0:
        return -1
    y = z*z - 4*r*r*b
    return int(y > 0) - int(y < 0)


def direct(k, bound):
    """One partition per product suffices until the first ambiguity.

    Each side has smaller value than its parent product. Hence at the very
    first ambiguity, either side of any proper split has a unique atom list.
    Every atom list of length >= 2 has such a split. Comparing one resulting
    list per split therefore detects the first ambiguity, even if longer
    lists occur. No geometric or atomic lower bound is used.
    """
    first = {}
    collisions = defaultdict(list)
    count = 0
    for a in range(k+1, isqrt(bound)+1, k):
        for b in range(a, bound//a+1, k):
            n = a*b
            count += 1
            if n in first:
                collisions[n].append((a,b))
            else:
                first[n] = a

    @lru_cache(None)
    def atoms(m):
        if m not in first:
            return (m,)
        u = first[m]
        return tuple(sorted(atoms(u) + atoms(m//u)))

    g = min(collisions)
    def sides(n):
        return [(first[n], n//first[n])] + collisions[n]
    for n in sorted(collisions):
        ways = {tuple(sorted(atoms(u)+atoms(v))) for u,v in sides(n)}
        if len(ways) > 1:
            assert len(ways) == 2 and all(len(w) == 2 for w in ways)
            return (g, sides(g)), (n, sides(n)), count
    raise AssertionError(("no overcount at or below bound", k, bound))


def event(k, hit, u, v):
    n, pairs = hit
    (a,b),(c,d) = pairs
    assert a < c <= d < b and a*b == c*d == n
    assert (a,b,c,d) == (u*v,(k+u)*(k+v),u*(k+v),v*(k+u))
    outer, inner = F(a+b,2), F(c+d,2)
    x = F(d-c,2)
    assert outer-inner == F(k*k,2) and x == F((v-u)*k,2)
    assert inner*inner - x*x == n
    return dict(product=n, u=u, v=v, outer_a=a, outer_b=b, inner_c=c, inner_d=d,
                starts=3 if x == 0 else 4, outer_radius=outer, inner_radius=inner,
                gap=outer-inner, offset=x, separation=2*x, relative=x/inner,
                pane=x/outer)


def getrow(k):
    t = k+1
    u = max(i for i in range(1,isqrt(t)+1) if t%i == 0)
    bound,p,q = min((i*j*(k+i)*(k+j),i,j) for i in range(2,k)
                    if gcd(i,k)==1 for j in (pow(i,-1,k),))
    g,e,count = direct(k,bound)
    assert e[0] == bound and (g[0] == e[0]) == (u > 1)
    return dict(G=event(k,g,u,t//u), E=event(k,e,p,q), splits=count)


def dec(q):
    return Decimal(q.numerator)/Decimal(q.denominator)


def fmt(q):
    return f"{q:.9f}"


def delta(row):
    return Decimal(row["E"]["product"]).sqrt()-Decimal(row["G"]["product"]).sqrt()


def short(ev):
    return dec(ev["inner_radius"]) - Decimal(ev["product"]).sqrt()


def metrics(row, baseline):
    """Yield label, exact zero test, baseline comparison and absolute comparison."""
    for name in ("G","E"):
        v, t = row[name], baseline[name]
        for prop in ("gap","offset","separation","relative","pane"):
            x = v[prop]
            yield name+"_"+prop, x==0, compare(0,0,t[prop]-x), compare(0,0,ref-x)
        R, n = v["inner_radius"], v["product"]
        yield (name+"_shortfall", R*R==n,
               compare(t["product"], n, t["inner_radius"]-R), compare(0,n,ref-R))
    e, g = row["E"]["product"], row["G"]["product"]
    assert baseline["G"]["product"] == baseline["E"]["product"]
    yield "height_difference", e==g, compare(e,g,0), compare(e,g,ref)


def spans(keys):
    out = []
    for i in keys:
        if out and i == out[-1][1]+1:
            out[-1][1] = i
        else:
            out.append([i,i])
    return ", ".join(str(a) if a==b else f"{a}–{b}" for a,b in out) or "none"


def main():
    rows = {k:getrow(k) for k in steps}
    t = rows[ref]
    assert t["G"] == t["E"]
    assert (t["G"]["inner_radius"],t["G"]["offset"], t["G"]["product"]) == (6119,322,37338477)
    groups = defaultdict(lambda: [[],[],[],[]])
    trans = {name:[] for name in ("G","E")}
    data = []
    for k,r in rows.items():
        entry = dict(K=k,splits_through_E=r["splits"])
        for name in trans:
            v = r[name]
            for prop,x in v.items():
                entry[name+"_"+prop] = x
            entry[name+"_shortfall_decimal"] = fmt(short(v))
            go = k+1 in rows and v["starts"]==4 and rows[k+1][name]["starts"]==3
            entry[name+"_to_three"] = int(go) if k+1 in rows else ""
            if go:
                trans[name].append(k)
        entry["height_difference_decimal"] = fmt(delta(r))
        for label,zero,c,d in metrics(r,t):
            for threshold,comp in [("baseline",c), ("322",d)]:
                bucket = 0 if zero else comp+2
                groups[label,threshold][bucket].append(k)
                entry[label+"_vs_"+threshold] = ("zero","lt","eq","gt")[bucket]
        data.append(entry)
    expected = [n*n-2 for n in range(3,isqrt(steps[-1]+1)+1)]
    assert trans["G"] == expected
    assert set(expected) <= set(trans["E"])
    with (base/"gaps.csv").open("w",newline="",encoding="utf-8") as f:
        w = csv.DictWriter(f,fieldnames=list(data[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(data)
    ev=t["G"]
    out = ["# Gaps at the first two events", "",
           f"Steps 3 through 1,000. The scan enumerated {sum(r['splits'] for r in rows.values()):,} unordered nonunit splits. "
           "G is the first shared height. E is the first Euler overcount. "
           "The last step has no successor in this scan.", "",
           "Run **python -B scan.py** with Python 3.9 or newer. The script uses only the standard library. "
           "It enumerates all splits up to the predicted Euler product. It finds the first repeated product and the first product with two distinct unordered atom lists directly. "
           "It checks both products, all four sides at each event and the transition families against the formulas. "
           "The comparisons use integers and fractions, including sign checks before squaring radicals.", "",
           "## Reading the table", "",
           "For inner split c ≤ d the radius is R = (c+d)/2 and offset x = (d−c)/2. "
           "Offset is the horizontal distance to the centreline. Separation 2x is zero when only one inner mark exists. "
           "Gap is the outer radius minus R. Shortfall is R − √(cd). "
           "Relative and pane are x divided by R and by the outer radius, respectively. "
           "Height difference means √E − √G with E and G taken as products.", "",
           f"At K = 322 both events have gap {ev['gap']}, offset {ev['offset']}, separation {ev['separation']}, "
           f"shortfall {fmt(short(ev))} to nine places, relative {ev['relative']} and pane {ev['pane']}. "
           "Their height difference is zero.", "",
           "Baseline compares each quantity to its value at step 322. The other threshold is the number 322 itself. "
           "For a ratio the latter comparison is automatic. Counts are disjoint. "
           "Positive equality excludes zero. At baseline zero the zero column gives all equalities. "
           "In [the full scan](gaps.csv) the comparison labels are zero, lt, eq and gt, respectively. "
           "Fraction columns use p/q. Decimal columns are rounded for display.", "",
           "| Quantity | Threshold | Zero | Positive below | Positive equal | Above | Total ≤ | Positive equality steps |",
           "|---|---|---:|---:|---:|---:|---:|---|"]
    for (name,threshold),(a,b,c,d) in groups.items():
        assert len(a+b+c+d)==len(rows)
        out.append(f"| {name} | {threshold} | {len(a)} | {len(b)} | {len(c)} | {len(d)} | {len(a+b+c)} | {spans(c)} |")
    out.extend(["","## Steps followed by four marks becoming three","",
                "Each listed K has four ordered starts and K+1 has three. The two steps use their own first event.",""])
    for key,vals in trans.items():
        out += [f"**{key}** ({len(vals)})  {spans(vals)}",""]
    extra = sorted(set(trans["E"])-set(expected))
    out += ["**Only E**  "+spans(extra),"","## Positive distances no larger than their values at step 322",""]
    for (name,threshold),(_,b,c,_) in groups.items():
        if threshold == "baseline" and not name.startswith("E_") and name!="height_difference":
            out += [f"**{name}**  {spans(sorted(b+c))}",""]
        if threshold == "baseline" and name.startswith("E_"):
            geom=groups["G"+name[1:],threshold]
            diff=sorted(set(b+c)-set(geom[1]+geom[2]))
            omit=sorted(set(geom[1]+geom[2])-set(b+c))
            out += [f"**{name}**  Add {spans(diff)} to the corresponding G list and remove {spans(omit)}.",""]
    (base/"summary.md").write_bytes(("\n".join(out).rstrip()+"\n").encode("utf-8"))
    print("Direct enumeration and all comparisons passed for",len(rows),"steps.")


if __name__ == "__main__":
    main()
