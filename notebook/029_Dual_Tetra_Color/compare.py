"""Offline notebook 029. Read an existing v4 run, never evolve it or write to the lab."""
from pathlib import Path
import sys, csv, json, hashlib
import numpy as np

HERE = Path(__file__).resolve().parent
LAB = HERE.parent / "TriOcta_Lab"
RUN = LAB / "runs" / "20261224-075609-de3726"
sys.path.insert(0, str(LAB / "v40"))
from dual_tetra_mapper import dual_tetra_vertices, DualTetraConfig
from rsb_model import RSBModel, RSBParams

# The launch geometry is an explicit proposal. Select the non-(+++) vertex
# triple and its antipodes in the original v4 vertex order. The apex is inactive.
cfg = DualTetraConfig()
ta,tb = dual_tetra_vertices(cfg)
a,b = ta[1:],tb[1:]
np.testing.assert_array_equal(a,-b)
q1 = np.pi*np.array([0,1,-1])/(3*cfg.scale)
q2 = np.pi*np.array([2,-1,-1])/(3*np.sqrt(3)*cfg.scale)
np.testing.assert_allclose(a@q1, [0,2*np.pi/3,-2*np.pi/3],atol=1e-14)
np.testing.assert_allclose(q1@q2,0,atol=1e-14)

def write(name,cols):
    with (HERE/name).open('w',newline='',encoding='utf8') as f:
        out=csv.writer(f)
        out.writerow(cols)
        out.writerows(zip(*cols.values(),strict=True))

def readouts(x):
    n=np.sum(abs(x)**2,axis=1)
    return abs(x@np.exp(-1j*np.column_stack((np.zeros(3),a@q1,b@q1))))**2/(3*n[:,None])

def maxerr(x,y):
    return float(np.max(np.abs(x-y)))

# Spectrum-weighted XYZ, normalized to unit Y for a constant transmission of 1.
# CIE 2019, DOI 10.25039/CIE.DS.xvudnb9b, 1 nm samples (CC BY-SA 4.0).
cie = HERE / "CIE_xyz_1931_2deg.csv"
assert hashlib.sha256(cie.read_bytes()).hexdigest()=="fa663e3535a7e0763a745993a1f0a192eb0275ac46ad2d1befd7626841e713c1"
data=np.loadtxt(cie,delimiter=',')
wavelength=data[:,0]
assert np.array_equal(wavelength,np.arange(360,831))
sun=(550/wavelength)**5/np.expm1(1.438776877e7/(5800*wavelength))
XYZ=sun[:,None]*data[:,1:]
XYZ/=XYZ[:,1].sum()
rgb_from_xyz=np.array([[12831/3959,-329/214,-1974/3959],
                      [-851781/878810,1648619/878810,36519/878810],
                      [705/12673,-2585/12673,705/667]])
def spectral_average(vertices):
    phase=(vertices@q1)[:,None]*(550/wavelength)
    h=np.exp(-1j*phase)
    return np.einsum('il,jl,lc->ijc',h,h.conj(),XYZ)/3

def field(x,vertices):
    return np.einsum('ni,nj,ijc->nc',x,x.conj(),spectral_average(vertices)).real

def chromaticity(vals):
    return vals[:,:2]/vals.sum(axis=1,keepdims=True)

def display_rgb(xyz):
    rgb=np.clip((xyz@rgb_from_xyz.T)*0.85,0,1)
    return np.where(rgb<=.0031308,12.92*rgb,1.055*rgb**(1/2.4)-.055)

def optical_test():
    with np.load(RUN/'history.npz',allow_pickle=False) as h:
        omega=h['Omega']
        k2=np.sum(abs(omega)**2,axis=1)
        assert np.all(np.isfinite(k2)&(k2>0))
        x=omega/np.sqrt(k2[:,None])
        t=h['t']
        z=h['Z_chiral']
        np.testing.assert_allclose(h['uxy_coords'][:,0],1/np.sqrt(3),rtol=0,atol=2e-15)
    f=readouts(x)
    delta=f[:,1]-f[:,2]
    C=np.cross(x.real,x.imag)
    # First row is recorded before the first update of the stored Z vectors.
    errors=dict(power=maxerr(f.sum(axis=1),1),mirror=maxerr(readouts(x.conj()),f[:,[0,2,1]]),
        common_phase=maxerr(readouts(x*np.exp(.73j)),f),
        chirality=maxerr(delta,2*C.sum(axis=1)/np.sqrt(3)),
        stored_Z_after_initialization=maxerr(delta[1:],2*z[1:].sum(axis=1)/(np.sqrt(3)*k2[1:])))
    ideal=np.exp(2j*np.pi/3*np.outer([0,1,-1],np.arange(3)))
    errors["three_controls"]=maxerr(readouts(ideal),np.eye(3))
    errors['real_input']=maxerr(*readouts(abs(x))[:,1:].T)
    A,B=field(x,a),field(x,b)
    errors['broadband_mirror']=maxerr(field(x.conj(),a),B)
    errors['broadband_real']=maxerr(field(abs(x),a),field(abs(x),b))
    xyA,xyB=chromaticity(A),chromaticity(B)
    # Independently evaluate the full wavelength integral for four frames.
    ii=np.array([0,100,1000,4999])
    spectral=abs(x[ii]@np.exp(-1j*(a@q1)[:,None]*550/wavelength))**2/3
    errors['direct_spectral_check']=maxerr(spectral@XYZ,A[ii])
    assert max(errors.values()) < 1e-13, errors
    write('tetra_observations.csv',dict(sample=range(len(t)),t=t,I0=f[:,0],I_A=f[:,1],I_B=f[:,2],
          A_minus_B_550nm=delta,Y_lum_A=A[:,1],Y_lum_B=B[:,1],xA=xyA[:,0],yA=xyA[:,1],xB=xyB[:,0],yB=xyB[:,1]))
    print('Tetra samples',len(t),'maximum errors',errors)
    print('Sample 100',f[100],delta[100],A[100],B[100],xyA[100],xyB[100])
    print('Mean |dY|',np.mean(abs(A[:,1]-B[:,1])),'peak |dY|',np.max(abs(A[:,1]-B[:,1])))
    return x,dict(samples=len(t),max_errors=errors,mean_abs_Y_difference=float(np.mean(abs(A[:,1]-B[:,1]))),
                  sample100=dict(power=f[100].tolist(),xyz_A=A[100].tolist(),xyz_B=B[100].tolist()))

def fb_test():
    with np.load(RUN/'rsb.npz',allow_pickle=False) as h:
        psi=h['psi']
    # The saved config leaves channel-substep parameters at the bundled defaults.
    p=RSBParams()
    model=RSBModel(p)
    after=np.stack([model._apply_channel_recursion(x) for x in psi])
    v,l,s=psi.transpose(1,0,2,3)
    forward=np.cos(p.theta)*v+np.sin(p.theta)*l
    targets=[-np.sin(p.theta)*v+np.cos(p.theta)*l,np.exp(1j*p.phi)*s]
    power=lambda a: np.sum(abs(a)**2,axis=(1,2))
    stats={}
    cols={'rsb_step':range(len(psi))}
    for j,(name,rate,z) in enumerate(zip(('long','short'),(p.alpha_L,p.beta_S),targets),1):
        feed=np.sqrt(rate)*forward
        base=power(z)+power(feed)
        cross=2*np.real(np.sum(z.conj()*feed,axis=(1,2)))
        final=power(after[:,j])
        err=maxerr(final,base+cross)
        assert err<1e-13
        cols.update({name+'_without_cross':base,name+'_cross':cross,name+'_actual':final})
        stats[name]=dict(positive=int(np.sum(cross>1e-12)),negative=int(np.sum(cross< -1e-12)),
                         near_zero=int(np.sum(abs(cross)<=1e-12)),minimum=float(cross.min()),
                         maximum=float(cross.max()),max_error=err)
    print("RSB inputs",len(psi),stats)
    write('return_interference.csv',cols)
    return stats

if __name__=="__main__":
    x,tri=optical_test()
    fb=fb_test()
    (HERE/'checks.json').write_text(json.dumps(dict(run=RUN.name,triad=tri,returns=fb),indent=2))
