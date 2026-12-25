"""Direct checks of paper 003, pp. 5-16. No successor, cusp or fitted trajectory is supplied here."""
from hashlib import sha256
import json
from pathlib import Path
import platform
import sympy as sp

HERE = Path(__file__).resolve().parent
SOURCES = {
    "../001_TriOctagon/TriOctagon.pdf": "851d69441a227fc9015e5581c395fa5743d6ced3125ba956a7c61689bf6a3ba4",
    "../002_D24/TriOctagon_D24-CP-Octant-Ridge.pdf": "624111d01f327519bb3f8764b68c87e8925a622ef7c4f5183cfa40c1cfff751b",
    "TriOcta_violations.pdf": "f3c5e0030edc82b233585d40c7dd42ae4046a4c5a81576e798511b4eeee5af87"
}
pi=sp.pi
phi, lam0, lam1, eta = sp.symbols("phi lambda0 lambda1 eta",real=True)
kappa,A = sp.symbols("kappa A",positive=True)
p=12/pi
step=pi/12
m=sp.cos(12*phi)

def degrees(z):
    return sp.simplify(z*180/pi)
def principal(z):
    return sp.simplify((degrees(z)+180)%360-180)
def check_zero(z):
    assert sp.simplify(z)==0,z

def discrete():
    # Accumulate log scale ratios instead of assigning values to the lambdas.
    total=sp.S.Zero
    rows=[]
    for n in range(25):
        angle=phi+n*step
        mod=sp.trigsimp(m.subs(phi,angle))
        check_zero(mod-(-1)**n*m)
        check_zero(total-(n*lam0+(n%2)*lam1*m))
        rows.append(dict(n=n,advance_deg=int(degrees(n*step)),modulation=str(mod),
                         log_scale_ratio=str(total)))
        total=sp.expand(total+lam0+lam1*mod)
    assert rows[12]["advance_deg"]==180 and rows[24]["advance_deg"]==360
    assert len({r["advance_deg"]%360 for r in rows})==24
    assert len({(30*i)%360 for i in range(12)})==12
    return dict(rotation_nodes_deg=list(range(0,360,30)),steps=rows,
                scope="Only the printed phase and curvature updates. No identity map or threshold assumed.")

def phase():
    # The derivative is taken in radians. Evaluate the exact printed families at p. 9.
    derivative=sp.diff(m,phi)
    def readings(x):
        return dict(phi_deg=str(degrees(x)),cos12phi=str(m.subs(phi,x)),
                    slope_per_radian=str(derivative.subs(phi,x)),
                    delta_CP_principal_deg=int(principal(2*x-pi/2)))
    stationary=[readings(j*step) for j in range(24)]
    assert all(r['slope_per_radian']=="0" for r in stationary)
    assert sum(r["cos12phi"]=="1" for r in stationary)==12
    printed=[readings(-pi/24+k*pi/6) for k in range(12)] # ±k give the same set
    target=[readings(v*pi/24) for v in (-1,1)]
    assert all(r["cos12phi"]=="0" and r["slope_per_radian"]=="12" for r in printed)
    assert [r["delta_CP_principal_deg"] for r in target]==[-105,-75]
    assert [r["slope_per_radian"] for r in target]==["12","-12"]
    return dict(derivative=str(derivative),stationary=stationary,printed_family=printed,
                printed_distinct_CP_angles=sorted({r['delta_CP_principal_deg'] for r in printed}),
                angles_for_proposed_pair=target)

def continuous():
    # Average the printed RHS over one full period with kappa fixed, as in sec. 6.
    f=1+eta*m
    period=pi/6
    mean=sp.simplify(sp.integrate(f,(phi,0,period))/period)
    assert mean==1
    rhs=A*kappa**p*f
    mean_rhs=A*kappa**p*mean
    slope=sp.simplify(kappa*sp.diff(mean_rhs,kappa)/mean_rhs)
    check_zero(slope-p)
    # Chain rule for the local slope where the logs and derivatives exist.
    q=sp.Symbol("dphi_dlogkappa",real=True)
    local=sp.simplify((kappa*sp.diff(rhs,kappa)+q*sp.diff(rhs,phi))/rhs)
    check_zero(local-p+12*q*eta*sp.sin(12*phi)/f)
    bounds={}
    for value in (0,sp.Rational(95,100)):
        limits=[1-value,1+value]
        assert limits[0]>0
        bounds[str(value)]=list(map(str,limits))
    return dict(exponent=str(p),exponent_decimal=str(p.evalf(12)),
                p_minus_11_over_3=str((p-sp.Rational(11,3)).evalf(12)),
                mean_factor=str(mean),mean_rhs=str(mean_rhs),mean_rhs_log_slope=str(slope),
                local_slope=str(local),modulation_bounds_by_eta=bounds,
                scope="Uniform phase average at fixed positive scale. No time averaging or PDE simulation.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for filename,expected in SOURCES.items():
        assert sha256((HERE/filename).read_bytes()).hexdigest()==expected
    res=dict(sources=SOURCES,python=platform.python_version(),sympy=sp.__version__,
             method="Exact integer and symbolic checks. Decimals for display only. No random inputs.",
             discrete=discrete(),phase=phase(),continuous=continuous())
    (HERE/"results.json").write_text(json.dumps(res,indent=2)+"\n",encoding="utf8")
    print("Direct consistency checks completed, including discrepancies reported in the notes.")
    print(res['discrete']['steps'][12],res['discrete']['steps'][24])
    print(res['phase']['angles_for_proposed_pair'])
    print(res['phase']['printed_distinct_CP_angles'])
    print(res['continuous'])
