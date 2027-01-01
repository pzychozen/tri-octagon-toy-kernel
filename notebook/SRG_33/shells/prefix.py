"""Exact model pair matching c_0 through c_64. Uses no zeta coefficients."""
from fractions import Fraction as F
from math import lcm
if not __debug__:raise RuntimeError("Enable assertions")
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def eval_int(a,x):
    y=0
    for v in reversed(a):y=y*x+v
    return y
# u=(s-2)(s+1). P is monic with simple roots -4,...,-69.
d=66
P=[1]
for i in range(4,d+4):P=mul(P,[i,1])
a=F(1,4)
T=2**100
w=F(9,4)-a*a+T*T
norm2=1/(w*w+4*a*a*T*T)
# b=(w+2iaT)*norm2, 1/b=w-2iaT
x=1/(2*w)
y=2*w*norm2
assert x!=y and x*y==norm2 and max(x,y)<F(1,70)
Q=[1,x+y,x*y]
V=[1,2*w*norm2,norm2]
assert V[1]**2<4*V[2] and (w*w+(2*a*T)**2)*norm2==1
PQ=mul(P,Q)
U=[]
for k in range(d):U.append(PQ[k]-sum(V[j]*U[k-j] for j in range(1,min(k,2)+1)))
U.append(P[-1])
UV=mul(U,V)
assert UV[:d]==PQ[:d] and UV[d]!=PQ[d] and UV[-1]==PQ[-1]
# Test U(-j ± 1/2) by evaluating a positive multiple of 2^d U(v/2).
scale=lcm(*(c.denominator for c in U))
W=[int(c*scale)*2**(d-k) for k,c in enumerate(U)]
assert all(eval_int(W,-2*j-1)*eval_int(W,-2*j+1)<0 for j in range(4,d+4))
print('P roots -4 through -69. U has 66 disjoint half-unit sign changes below -9/4.')
print('Pairs in Q are on line. V quartet at 1/2 ± 1/4 ± i*',T)
print('PQ and UV agree through degree 65 in u and at top degree 68, differ at degree 66.')
print('Multiply both by cosh(s-1/2) to obtain entire symmetric order-one models.')
print('At s=2 their logarithmic derivatives agree through degree 64. PASS')
