"""Rational certificate for the fixed D tail. No GPU or special functions.
See FINITE_WINDOW.md for analytic premises and definitions."""
from fractions import Fraction as F
from math import factorial, comb

if not __debug__:
    raise RuntimeError("Enable assertions")

def log_lower(i):
    # ln(1+i/B) = 2 atanh(i/(2B+i)), truncated below for 0 <= i <= B.
    t = F(i,2*B+i)
    return sum(2*t**h/h for h in range(1,14,2))

def pi_check():
    # Machin's identity and alternating series.
    def at(q,n):
        return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    assert F(314,100) < 16*at(5,6)-4*at(239,3)
    assert 16*at(5,7)-4*at(239,2) < F(22,7)

x, M, B, U = 42000, 60000, 1024, 10**20
pi_check()
L = [log_lower(i) for i in range(B+1)]
lower = 0
for j in range(15,30):
    width=2**j//B
    for i in range(B):
        # Width many integers are smaller than end. Lower bound their logs at the start.
        end=(B+i+1)*width
        gamma_hi=F(44*end,7)/(j*L[B]+L[i])
        lower += (U*width*2*x)//(x*x+gamma_hi**2)
D = F(lower,U)
print("Tail lower bound in units of 10^-20",lower)
assert D>F(469,100)
# Upper bound from psi(t)<log t and zeta'/zeta < 0 for s>1.
s=F(2*x+1,2)
l=F(881,100)
assert sum(l**i/factorial(i) for i in range(50)) > s/F(628,100)
A=1/s+1/(s-1)+l/2
assert A<F(441,100)
r=F(2*x-3,2*x+3)
assert r==F(27999,28001)
assert r*(1+F(3,2*10**8)) < 1-F(1,14010)
assert sum(F(comb(M,i),14010**i) for i in range(16))>F(500,7)
e=F(7,500)
assert 1+F(1001,1000)*(2*e+e**2)<F(1029,1000)
assert (1+r)/(1-r)==28000
gap=6*((1-e)**2*F(469,100)-F(1029,1000)*F(441,100))
assert gap>F(13,100) and gap/28000>F(46,10**7)
print("Model window minus target exceeds",gap)
print("Some absolute raw lag error exceeds 0.0000046 by lag",M-1)
print("PASS. External zero-height input and analytic identities are in FINITE_WINDOW.md.")
