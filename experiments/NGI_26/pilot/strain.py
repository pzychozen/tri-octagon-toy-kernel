"""Exact symbolic tests of the separate strain note. Requires SymPy."""
from sympy import symbols, Matrix as M, eye, zeros, trace, sqrt, simplify, diff
a,b,c,d,e,f,r,k,h,x,y,z=symbols('a b c d e f r k h x y z',real=True)
n=M([0,0,1])
E=[M([1,0,0]),M([-1,sqrt(3),0])/2,M([-1,-sqrt(3),0])/2]
P=eye(3)-n*n.T
assert sum((v*v.T for v in E),zeros(3))==3*P/2
# Most general trace-free gradient with curl parallel to z (or zero).
G=M([[a,b,c],[d,e,f],[c,f,-a-e]])
def reconstruct(H):
    return H+(H.T*n-trace(H)*n)*n.T
def measurement(columns):
    return sum((2*v*w.T/3 for v,w in zip(columns,E)),zeros(3))
H=measurement([G*v for v in E])
assert simplify(H-G*P)==zeros(3)
assert simplify(reconstruct(H)-G)==zeros(3)
assert simplify(-trace(H)-n.dot(G*n))==0
# Unseen shear if the axis is arbitrary.
B=M([1,0,0])*n.T
assert B*P==zeros(3) and trace(B)==0 and B!=zeros(3)
# Smooth divergence-free polynomial with curl along z at zero.
q=x+x**3+x**5
U=M([q-k*y,k*x,-diff(q,x)*z])
J=U.jacobian([x,y,z]);assert simplify(trace(J))==0
def at(w):return U.subs(dict(zip((x,y,z),w)))
Hh=measurement([(at(h*v)-at(-h*v))/(2*h) for v in E])
A=simplify(-trace(Hh))
fine=simplify((4*A.subs(h,h/2)-A)/3)
assert simplify(A+1+3*h**2/4+11*h**4/16)==0
assert simplify(fine+1-11*h**4/64)==0
assert simplify((A.subs(h,r*h)-r*r*A)/(1-r*r)+1-11*r**2*h**4/16)==0
# Curl in the core of the supplied cutoff example.
def curl(V):
    return M([diff(V[2],y)-diff(V[1],z),diff(V[0],z)-diff(V[2],x),diff(V[1],x)-diff(V[0],y)])
V=curl(M([-a*y*z,a*x*z,-k*(x*x+y*y)/2]))
W=curl(V)
assert W==2*k*n and W.dot(V.jacobian([x,y,z])*W)==8*a*k*k
print('Gradient recovered. Axial test',A,'two radii',fine)
