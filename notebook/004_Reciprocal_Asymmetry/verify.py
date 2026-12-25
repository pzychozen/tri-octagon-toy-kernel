"""Reproduce the two selections of constants and equation (1) of paper 004.
Run with python -B verify.py from the activated torment environment.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import platform

import mpmath
from mpmath import mp, iv
import sympy as sp

BASE = Path(__file__).resolve().parent
SOURCE = "Scale_Invariant_Reciprocal_Asymmetry.pdf"
EXPECTED = "b6cd62bc9c7cf69b20ea44ab208272592e09a0ef3c36df97b36cad4559a0b97b"
mp.dps = 80
iv.dps = 60

def delta(a, b):
    return abs(a/b - b/a)

def theta(a, b, ctx=mp):
    return delta(a, b) / ctx.sqrt(a*b)

def show(x):
    return mp.nstr(x, 40)

def constants(k, ctx):
    return {f"√{k}": ctx.sqrt(k), "φ": (1 + ctx.sqrt(5))/2,
            "π": +ctx.pi, "e": +ctx.e}

def enumerate_pairs(k):
    # Respective lists on pp. 3 and 4. Self-pairs give zero, reversed pairs agree.
    c, ic = constants(k, mp), constants(k, iv)
    data = {}
    for i,j in combinations(c, 2):
        a,b = c[i],c[j]
        u,v = ic[i],ic[j]
        val = theta(a,b)
        alt = abs(a*a-b*b)/(a*b*mp.sqrt(a*b))
        assert abs(val-alt) < mp.mpf("1e-75")
        data[i+","+j] = {"Δ": (delta(a,b),delta(u,v)),
                         "θ": (val,theta(u,v,iv))}
    out = {}
    for key in ("Δ","θ"):
        order = sorted(data, key=lambda p:data[p][key][0])
        assert len(order)==6 and data[order[0]][key][1]>0
        assert all(data[p][key][1] < data[q][key][1] for p,q in zip(order,order[1:]))
        out[key] = [{"rank":i,"pair":p,"value":show(data[p][key][0]),
                     "interval":str(data[p][key][1])} for i,p in enumerate(order,1)]
    return out

def properties():
    a,b,t = sp.symbols("a b t",positive=True)
    def f(x,y):
        return abs(x/y-y/x)/sp.sqrt(x*y)
    assert sp.simplify(f(b,a)-f(a,b))==0
    assert sp.simplify(f(t*a,t*b)-f(a,b)/t)==0
    assert sp.simplify(abs(t*a/(t*b)-t*b/(t*a))-abs(a/b-b/a))==0
    c=constants(3, mp)
    u,v=c["√3"],c["φ"]
    assert theta(2*u,2*v) == theta(u,v)/2
    return {"lemma_2_exchange":True, "lemma_1_invariance_for_all_positive_inputs":False,
            "common_scaling":"Δ(λa,λb) = Δ(a,b). θ(λa,λb) = θ(a,b)/λ for λ > 0.",
            "theta_at_1":show(theta(u,v)), "theta_at_2":show(theta(2*u,2*v)),
            "ordering_preserved_for_common_positive_multiplier":True}

def exact_bounds():
    # θ^(-4) = 27 φ^14 = 27(843+377√5)/2. For positive rational q,
    # θ>q iff 2/(27q^4) - 843 > 377√5. Compare with integer arithmetic.
    def below(q):
        z = 2/(27*q**4) - 843
        return z>0 and z*z>377**2*5
    lo, hi = "0.081414604613592925", "0.081414604613592926"
    l, h = Fraction(lo), Fraction(hi)
    assert below(l) and not below(h)  # radical on RHS is irrational
    assert Fraction("0.08141") < l < h < Fraction("0.08142") < Fraction(1,12)
    assert Fraction(1,12)-l < Fraction("0.00193") < Fraction("0.002")
    return [lo,hi]

def twelve():
    x = (1+sp.sqrt(5))/2
    assert sp.simplify(3-x*x-x**(-2))==0
    assert sp.expand(x**14)==377*x+233
    # All roots and bases are positive. Compare the exact forms via fourth powers.
    direct = (3-x**2)/(sp.sqrt(3)*x)**sp.Rational(3,2)
    assert sp.simplify(direct**(-4)-27*x**14)==0
    c = constants(3,mp)
    a,b = c["√3"],c["φ"]
    v = theta(a,b)
    exact = 1/(mp.power(3,mp.mpf(3)/4)*mp.power(b,mp.mpf(7)/2))
    assert abs(v-exact) < mp.mpf("1e-75")
    gap = mp.mpf(1)/12-v
    n=5
    fn,fp = (int(sp.fibonacci(k)) for k in (n,n+1))
    assert fp*fp-3*fn*fn == -11 and (-1)**n == -1
    return {"pp_8_9_closed_form":"1 / (3^(3/4) φ^(7/2))",
            "theta_to_minus_four":"27 (377φ + 233), irrational",
            "strict_rational_bounds":exact_bounds(),"theta":show(v),
            "gap_below_1_over_12":show(gap), "percent_of_reference_below":show(1200*gap),
            "p7_gap_lt_0.002":True, "pp8_9_gap_lt_0.00193":True,
            "pp8_9_printed_digits":"0.081412… and 0.001921…",
            "p7_fibonacci_test":{"n":n,"F_n":fn,"F_n_plus_1":fp,
                                 "left":fp**2-3*fn**2,"right":(-1)**n,
                                 "sqrt_of_sqrt3_times_phi":show(mp.sqrt(a*b))}}

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    digest=sha256((BASE/SOURCE).read_bytes()).hexdigest()
    assert digest == EXPECTED
    p3, p4 = enumerate_pairs(2), enumerate_pairs(3)
    assert [p3[k][0]["pair"] for k in ("Δ","θ")]==["√2,φ","π,e"]
    assert [r["pair"] for r in p4["θ"]] == ["√3,φ","π,e","√3,e","φ,e","√3,π","φ,π"]
    c=constants(3,mp)
    printed = {"√3,φ":"0.08141","π,e":"0.09940","φ,e":"0.24473"}
    checks = {}
    for p,v in printed.items():
        a,b = p.split(",")
        z=theta(c[a],c[b])
        checks[p]={"printed":v,"observed":show(z),
                   "agrees_at_five_decimal_places":abs(z-mp.mpf(v))<mp.mpf("0.000005")}
    assert [v["agrees_at_five_decimal_places"] for v in checks.values()]==[True,True,False]
    data={"source":SOURCE,"original_filename":"Scale_Invariant Reciprocal_Asymmetry.pdf",
          "sha256":digest, "environment":{"python":platform.python_version(),
          "mpmath":mpmath.__version__, "sympy":sp.__version__, "decimal_digits":mp.dps,
          "interval_digits":iv.dps, "numeric_crosscheck_absolute_tolerance":"1e-75",
          "seed":None}, "p3_pair_values":p3, "pp4_6_pair_values":p4,
          "p3_theta_lock_printed":"0.244729…","pp4_6_printed_comparison":checks,
          "p4_gap_below_one_tenth_pi_e":show(mp.mpf("0.1")-theta(c["π"],c["e"])),
          "p6_three_named_pairs_in_relative_order":True,
          "p6_three_named_pairs_are_the_lowest_three":False,
          "p6_symmetry":properties(),"pp7_9_twelve":twelve()}
    (BASE/"results.json").write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    for section in ("environment","pp4_6_printed_comparison","p6_symmetry","pp7_9_twelve"):
        print(section, data[section])
    for k in ("Δ","θ"):
        print("p. 3", k,[(r["pair"],r["value"][:10]) for r in p3[k]])
    print("pp. 4-6",[(r["pair"],r["value"][:12]) for r in p4["θ"]])
if __name__=="__main__":
    main()
