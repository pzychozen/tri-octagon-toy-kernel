"""Paper 002. Only direct checks of the printed formulas, with no fitted inputs."""
from hashlib import sha256
from pathlib import Path
from math import pi, sin, cos, sqrt, radians
import json
import platform
import numpy as np

HERE = Path(__file__).resolve().parent
SOURCES = {
    "../001_TriOctagon/TriOctagon.pdf": "851d69441a227fc9015e5581c395fa5743d6ced3125ba956a7c61689bf6a3ba4",
    "TriOctagon_D24-CP-Octant-Ridge.pdf": "624111d01f327519bb3f8764b68c87e8925a622ef7c4f5183cfa40c1cfff751b"
}
TOL = 1.e-12
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
for path,digest in SOURCES.items():
    assert sha256((HERE/path).read_bytes()).hexdigest()==digest
def norm(a):
    return float(np.linalg.norm(a))
def check(a,b):
    assert norm(a-b)<TOL,(a,b)

# 001 p.20 and p.24, 002 p.3. Use the stated orthonormal convention.
u=np.array([1.,1,1])/sqrt(3)
x=np.array([1.,-1,0])/sqrt(2)
y=np.array([1.,1,-2])/sqrt(6)
ep,em=(x+1j*y)/sqrt(2),(x-1j*y)/sqrt(2)
unit=np.eye(3)
F=np.column_stack([u,ep,em])
check(F.conj().T@F,unit)
check(ep.conj(),em)
# Secs. 3 and 7.1. In the circular basis full conjugation conjugates
# the coefficients as well as swapping e+ and e-.
swap=np.array([[0.,1.],[1.,0.]])
for j in range(24):
    rot=np.diag(np.exp(1j*np.array([1.,-1.])*j*pi/12))
    check(swap@rot@swap,rot.conj().T)
    check(swap@rot.conj()@swap,rot)

def columns(eps,psi,phi,theta,appendix=False):
    b=cos(eps)*u+sin(eps)*(cos(psi)*x+sin(psi)*y)
    a,c=ep,np.exp(-1j*theta)*em
    if appendix: # p. 21, including phase once
        a,c=cos(psi)*a+sin(psi)*c,-sin(psi)*a+cos(psi)*c
    return np.column_stack((cos(phi)*a+sin(phi)*c,b,-sin(phi)*a+cos(phi)*c))

def R12(alpha,phase):
    a=cos(alpha)
    b=sin(alpha)*np.exp(-1j*phase)
    return np.array([[a,b,0],[-b.conjugate(),a,0],[0,0,1]])

def quartet(M):
    return float((M[0,0]*M[1,1]*M[0,1].conjugate()*M[1,0].conjugate()).imag)

def matrix_checks():
    psi,phi,theta=radians(30),radians(15),radians(90)
    alpha,phase=radians(.6),radians(0)
    R=R12(alpha,phase)
    check(R.conj().T@R,unit)
    check(R.conj().T,R12(-alpha,phase))
    rows=[]
    for eps in (0.,.10,-.10):
        main=columns(eps,psi,phi,theta)
        app=columns(eps,psi,phi,theta,True)
        check(app,columns(eps,psi,phi+psi,theta))
        check(columns(-eps,psi+pi,phi,theta),main)
        check(columns(-eps,psi+pi,phi,theta,True),app@np.diag([-1,1,-1]))
        for version,M in (("section 4",main),("appendix A",app)):
            G=M.conj().T@M
            check(G.diagonal(),np.ones(3))
            check(G[0,2],0.)
            overlap=float(abs(G[0,1])**2+abs(G[2,1])**2)
            check(overlap,sin(eps)**2)
            check(norm(G-unit),sqrt(2)*abs(sin(eps)))
            U=R.conj().T@M
            check(U.conj().T@U,G)
            check(U[2,:],M[2,:])
            if eps==0:
                a=phi+(psi if version=="appendix A" else 0)
                check(quartet(M),-cos(2*a)/(6*sqrt(3)))
            rows.append(dict(version=version,epsilon_rad=eps,overlap_squared_sum=overlap,
                gram_error=norm(G-unit),gram_error_after_R12=norm(U.conj().T@U-unit)))
    test=columns(0,0,0,pi/2)
    check(test,columns(0,0,0,pi/2,True))
    check(abs(test[0,2])**2,1/3)
    check(quartet(test),-1/(6*sqrt(3)))
    # Eqs. 7-9. Coefficient of alpha in R12(-alpha,phase) at alpha=0.
    H=np.array([[0,-1,0],[1,0,0],[0,0,0]],dtype=complex)  # phase=0
    small=columns(0,psi,phi,theta)
    residual=norm(R.conj().T@small-small-alpha*H@small)
    assert residual < alpha**2
    # Direct derivative at alpha=0 of |U_mu3|^2 from eq. 9.
    deriv=2*(small[1,2].conjugate()*small[0,2]).real
    return dict(test_angles_degrees=dict(psi=30,phi=15,theta=90,alpha=.6,charged_phase=0),
                rows=rows,zero_tilt_psi0_phi0_theta90=dict(e3_squared=float(abs(test[0,2])**2),
                p7_leading_value=0.,quartet=quartet(test),appendix_B_product=0.),
                R12_first_order_remainder_Frobenius=residual,mu3_squared_derivative_per_radian=float(deriv))

def grid_checks():
    # Sec. 2 phase-circle nodes. Index arithmetic is exact.
    k=range(24)
    actions={tuple((s*j+i)%24 for j in k) for i in k for s in (1,-1)}
    assert len(actions)==48
    assert all((-(-i+1))%24==(i-1)%24 for i in k)
    p10=[15*j for j in k if (-j-6)%24==j]   # CP after +90 degrees
    p13=[15*j for j in k if (2*j-2*6)%24==0]  # exponential equality only
    nextline=[15*j for j in k if (2*j-(12-2*6))%24==0]
    assert (p10,p13,nextline)==([135,315],[90,270],[0,180])
    return dict(actions=len(actions),rotations=24,step_deg=15,
                p10_scalar_angle_fixed_deg=p10,p13_exponential_solutions_deg=p13,
                p13_following_congruence_deg=nextline,
                grids_containing_90_deg=[n for n in [24,12,8] if 90%(360//n)==0])

def spacing():
    # Eqs. 10-12. Use the inputs printed on pp. 7, 14-15 only.
    E,L,dm=2.5,1300,2.44e-3
    d=pi/12
    C=1.27*dm*L
    mag=d*E**2/C
    exact_E=C/(C/E+d)
    check(C/exact_E-C/E,d)
    assert round(mag,1)==.4  # compare to one significant figure, report full value
    A=7.56e-5*2.8*.5*E/dm
    cos2=1-2*.022
    ratio=sqrt((cos2-A)**2+1-cos2**2)
    return dict(energy_GeV=E,L_km=L,dm2_eV2=dm,vacuum_spacing_magnitude_GeV=mag,
                exact_signed_step_for_positive_phase_increment_GeV=exact_E-E,
                A_using_printed_coefficient=A,eq12_substitution_magnitude_GeV=mag/ratio)

if __name__=="__main__":
    results=dict(sources=SOURCES,python=platform.python_version(),numpy=np.__version__,
        tolerance=TOL,randomness="none",frame="001 p.20 and 002 p.3, x dot y = 0, Hermitian inner product",
        rotation_tests="24 angles, linear exchange and full conjugation checked separately",
        columns=matrix_checks(),grid=grid_checks(),spectral_spacing=spacing())
    (HERE/"results.json").write_text(json.dumps(results,indent=2,allow_nan=False)+"\n",encoding="utf8")
    print(json.dumps(results,indent=2))
