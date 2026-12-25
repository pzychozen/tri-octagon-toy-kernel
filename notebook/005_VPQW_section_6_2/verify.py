"""Check VPQW §6.2, equation (9), the equal-circle dimensions and the ratio in 004.
The labels W, H and q are local to this reading note. No evolution is assumed.
"""
from hashlib import sha256
import json
from pathlib import Path
import platform
import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCES = {
    "VPQW_Quantum_Systems-2.pdf": "c199965bf8fc8f2e9e3b405505e43104bd5b21f2b2111213523e9cce19b3d55a",
    "../004_Reciprocal_Asymmetry/Scale_Invariant_Reciprocal_Asymmetry.pdf":
        "b6cd62bc9c7cf69b20ea44ab208272592e09a0ef3c36df97b36cad4559a0b97b"
}
root = sp.sqrt
half = sp.Rational(1,2)
phi = half + root(5)/2
q = phi/root(3)

def equal(a,b):
    residual = sp.simplify(a-b)
    assert residual == 0, (a, b, residual)

def report(x):
    return {"exact": str(x), "decimal": str(sp.N(x, 30))}

def equation_9():
    factor = root(3)/3
    rhs = factor*(half+root(5)/2)
    equal(q,rhs)
    equal(factor,1/root(3))
    equal(phi**2,phi+1)
    terms = (factor*half, factor*root(5)/2)
    equal(terms[0],root(3)/6)
    equal(terms[1],root(15)/6)
    equal(q,sum(terms))
    equal(terms[1]/terms[0],root(5))
    return {"p3_printed":"φ/√3 = (√3/3)(1/2 + √5/2)",
            "left_minus_right":str(sp.simplify(q-rhs)), "phi":report(phi),
            "common_factor":report(factor), "terms":[report(v) for v in terms],
            "sum":report(sp.expand(q)), "q":report(q)}

def figure_1():
    # With distance between centers equal to r, their midpoint is the origin.
    r,scale = sp.symbols("r scale",positive=True)
    x,y = sp.symbols("x y", real=True)
    left = (x+r/2)**2+y**2-r**2
    right = (x-r/2)**2+y**2-r**2
    equal(left-right,2*r*x)
    tips=sp.solve(left.subs(x,0),y)
    assert len(tips)==2
    top,bottom=root(3)*r/2,-root(3)*r/2
    assert set(tips)=={top,bottom}
    for t in tips:
        equal(left.subs({x:0,y:t}),0)
        equal(right.subs({x:0,y:t}),0)
    # Intersection of [-3r/2,r/2] and [-r/2,3r/2] on the center line.
    edges = (sp.Max(-3*r/2,-r/2),sp.Min(r/2,3*r/2))
    width = edges[1]-edges[0]
    height = top-bottom
    equal(width,r)
    equal(height,root(3)*r)
    equal(width/height,root(3)/3)
    equal(phi*width/height,q)
    equal((phi*width/height).subs(r,scale*r),q)
    equal(phi*width.subs(r,scale*r)/height.subs(r,scale*r),q)
    return {"status":"Dimension check from VPQW §§1-2 and Fig. 1. Connecting W/H to (9) is a reading of the diagram.",
            "conditions":"r>0, center separation r, horizontal axis through the centers",
            "tips_at_x_zero":[str(bottom),str(top)],"edges_at_y_zero":[str(e) for e in edges],
            "W":str(width),"H":str(height),"W_over_H":report(width/height),
            "phi_times_W_over_H":report(phi*width/height),"independent_of_radius":True}

def comparison():
    # Equation (1) in paper 004 at a=√3 and b=φ.
    inv=root(3)/phi
    equal(q*inv,sp.S.One)
    delta=abs(inv-q)
    geom=root(root(3)*phi)
    theta=delta/geom
    equal(theta,1/(3**sp.Rational(3,4)*phi**sp.Rational(7,2)))
    earlier=json.loads((HERE/"../004_Reciprocal_Asymmetry/results.json").read_text(encoding="utf8"))
    v=earlier["pp7_9_twelve"]["theta"]
    assert abs(sp.N(theta,55)-sp.Float(v,55)) < sp.Float("1e-40",55)
    return {"status":"Cross-reference to 004, equation (1). No direction of influence assumed.",
            "q":report(q),"reciprocal":report(inv),"delta":report(delta),
            "geometric_mean":report(geom),"theta":report(theta),
            "agrees_with_004_within_absolute_tolerance":"1e-40"}

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for filename,expected in SOURCES.items():
        assert sha256((HERE/filename).read_bytes()).hexdigest()==expected
    data={"source_sha256":SOURCES,"as_supplied":"VPQW a Novel_Geometric_Approach to Quantum Systems-2.pdf",
          "python":platform.python_version(),"sympy":sp.__version__,
          "method":"Exact algebra. 30 significant digits for display. 55 digits for cross-check against saved 004 result. No random inputs.",
          "section_6_2":equation_9(),"geometry":figure_1(),"comparison_004":comparison()}
    output=json.dumps(data,ensure_ascii=False,indent=2)
    (HERE/"results.json").write_text(output+"\n",encoding="utf8")
    print(output)

if __name__=="__main__":
    main()
