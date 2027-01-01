"""Re-evaluate the first 133 arithmetic coefficients with the integer method
of the supplied Addendum A. Formulae and tail bounds are in CERTIFICATE.md.
Only the parameters and output routine change. No change to the input file.
"""
from pathlib import Path
import json,hashlib,sys
import certify as c
from flint import arb as R, arb_series as S, ctx
c.P=2688;c.U=1<<c.P;c.K=132;c.J=2360;c.L=840;c.T=575;c.GAMMA_N=490
c.LOG2=c.small_log(c.I.lift(2))
path=Path('independent.json')
def check(ok):
    if not ok:raise ArithmeticError('comparison')
if '--recompute' in sys.argv:
    coeff=c.coefficients()
    path.write_text(json.dumps(dict(P=c.P,coeff=[[str(q.lo),str(q.hi)] for q in coeff]),indent=1)+'\n')
d=json.loads(path.read_text())
check(d['P']==c.P and len(d['coeff'])==133)
ctx.prec=4000
ctx.cap=134
z=S([0,1]);s=(2+z)/(1-z)
v=(s*(s-1)*s.zeta()*((s/2).lgamma()-(s/2)*R.pi().log()).exp()/2).log().derivative()*(1-z)**2
width=0
for j,(a,b) in enumerate(d['coeff']):
    a,b=int(a),int(b)
    check(a<v[j]*c.U and v[j]*c.U<b)
    width=max(width,b-a)
check(2*width*10**525<c.U)
print('All 133 Arb coefficients strictly inside the directed integer intervals.')
print('Maximum interval width for h is below 10^(-525).')
print('Integer input generator sha256',hashlib.sha256(Path('certify.py').read_bytes()).hexdigest())
