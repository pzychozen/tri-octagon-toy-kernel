module

public import TriOctagon.CurrentPotential

/-!
# GM01 E8, the exterior field of a finite radial body

Differentiate the actual scalar and vector potentials using their values
on an open neighborhood. Field components are derivatives on real 3-space.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.ExteriorField

open Stores Decay MomentLaw PosedSource Filter Topology
open RadialSource RadialMean NewtonKernel CurrentPotential

variable {x : V}

theorem direction {f : Scalar} {v : V → V → ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ f x)
    (hr : ∀ (p : ℝ → V), HasDerivAt p (axis i) 0 → p 0 = x →
      HasDerivAt (fun t => f (p t)) (v (p 0) (axis i)) 0) :
    d i f x = v x (axis i) := by
  let p : ℝ → V := fun t => x+t • axis i
  have hd : HasDerivAt p (axis i) 0 := by
    simpa only [one_smul,p] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have he : p 0 = x := by simp [p]
  have hh : DifferentiableAt ℝ f (p 0) := he.symm ▸ hf
  simpa only [he,d] using (hh.hasFDerivAt.comp_hasDerivAt 0 hd).unique (hr p hd he)

theorem magnitude_diff (hx : 0 < magnitude x) : DifferentiableAt ℝ magnitude x :=
  DifferentiableAt.sqrt (f := fun y => dot y y) (by unfold dot; fun_prop)
    (Real.sqrt_pos.mp hx).ne'

theorem inv_diff (hx : 0 < magnitude x) (k : ℕ) :
    DifferentiableAt ℝ (invR k) x := by
  unfold invR
  simp_rw [one_div]
  exact ((magnitude_diff hx).pow k).inv (pow_ne_zero _ hx.ne')

theorem k_diff (hx : 0 < magnitude x) : DifferentiableAt ℝ K x := by
  unfold K
  simp_rw [one_div]
  exact (magnitude_diff hx).inv hx.ne'

theorem grad_diff (hx : 0 < magnitude x) (a : V) :
    DifferentiableAt ℝ (fun y => grad y a) x :=
  DifferentiableAt.mul (by unfold dot; fun_prop) (inv_diff hx 3)

theorem hess_diff (hx : 0 < magnitude x) (a b : V) :
    DifferentiableAt ℝ (fun y => hess y a b) x :=
  DifferentiableAt.sub (DifferentiableAt.mul (by unfold dot; fun_prop) (inv_diff hx 5))
    ((differentiableAt_const (dot a b)).mul (inv_diff hx 3))

theorem dK (hx : 0 < magnitude x) (i : Fin 3) :
    d i K x = grad x (axis i) :=
  direction (v := grad) i (k_diff hx)
    (fun _ h e => newton_rate h (e.symm ▸ hx))

theorem dGrad (hx : 0 < magnitude x) (i : Fin 3) (a : V) :
    d i (fun y => grad y a) x = hess x (axis i) a :=
  direction (v := fun z u => hess z u a) i (grad_diff hx a)
    (fun _ h e => hessian_rate a h (e.symm ▸ hx))

theorem dHess (hx : 0 < magnitude x) (i : Fin 3) (a b : V) :
    d i (fun y => hess y a b) x = first x (axis i) a b :=
  direction (v := fun z u => first z u a b) i (hess_diff hx a b)
    (fun _ h e => first_rate a b h (e.symm ▸ hx))

theorem d_eq {f g : Scalar} (he : f =ᶠ[𝓝 x] g) (i : Fin 3) : d i f x = d i g x :=
  congrArg (fun L : V →L[ℝ] ℝ => L (axis i)) he.fderiv_eq

theorem d_scale {f : Scalar} (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin 3) :
    d i (fun y => c * f y) x = c * d i f x := by
  rw [d,fderiv_const_mul hf]
  rfl

theorem trace (hx : 0 < magnitude x) :
    hess x (axis 0) (axis 0) + hess x (axis 1) (axis 1) + hess x (axis 2) (axis 2) = 0 := by
  simp [hess,invR,dot,axis]
  field_simp
  simp only [radius_sq,dot]
  ring

variable (P : Profile) (G m C : ℝ) (b : V)

theorem field_g (hx : P.radius < magnitude x) (i : Fin 3) :
    d i (phi P G m) x = (-G*m)*grad x (axis i) := by
  have hp := P.positive.trans hx
  have he : phi P G m =ᶠ[𝓝 x] fun y => (-G*m)*K y := by
    filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact scalar P G m hy
  rw [d_eq he,d_scale (k_diff hp),dK hp]

theorem lap_g (hx : P.radius < magnitude x) : FieldWork.lap (phi P G m) x = 0 := by
  have hp := P.positive.trans hx
  have h (i : Fin 3) : d i (d i (phi P G m)) x = (-G*m)*hess x (axis i) (axis i) := by
    have he : d i (phi P G m) =ᶠ[𝓝 x] fun y => (-G*m)*grad y (axis i) := by
      filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact field_g P G m hy i
    rw [d_eq he,d_scale (grad_diff hp _),dGrad hp]
  rw [FieldWork.lap,h,h,h,← mul_add,← mul_add,trace hp,mul_zero]

theorem dA (hx : P.radius < magnitude x) (i j : Fin 3) :
    d i (FieldWork.comp (potential P C b) j) x =
      C * (hess x (axis i) (axis (j+1))*b (j+2) - hess x (axis i) (axis (j+2))*b (j+1)) := by
  have hp := P.positive.trans hx
  let g : Fin 3 → Scalar := fun k y => grad y (axis k)
  have he : FieldWork.comp (potential P C b) j =ᶠ[𝓝 x]
      fun y => C * (g (j+1) y*b (j+2) - g (j+2) y*b (j+1)) := by
    filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    simp only [FieldWork.comp,vector P C b hy,exteriorA,Pi.smul_apply,smul_eq_mul,cross_cyclic,g]
  have hd (k : Fin 3) : DifferentiableAt ℝ (g k) x := grad_diff hp _
  have hs (k l : Fin 3) := (hd k).mul_const (b l)
  have ht : DifferentiableAt ℝ (fun y => g (j+1) y*b (j+2) - g (j+2) y*b (j+1)) x :=
    (hs _ _).sub (hs _ _)
  rw [d_eq he,d_scale ht,d,fderiv_fun_sub (hs _ _) (hs _ _),
    fderiv_mul_const (hd _),fderiv_mul_const (hd _)]
  simp only [sub_apply,smul_apply,smul_eq_mul]
  have h (k : Fin 3) : fderiv ℝ (g k) x (axis i) = hess x (axis i) (axis k) := dGrad hp i _
  rw [h,h]
  ring

theorem field_b (hx : P.radius < magnitude x) (i : Fin 3) :
    FieldWork.curl (potential P C b) x i = C*hess x (axis i) b := by
  rw [cyclic,dA P C b hx,dA P C b hx]
  have ht : C * hess x (axis i) b =
      C * (hess x (axis i) b - b i * (hess x (axis 0) (axis 0) +
        hess x (axis 1) (axis 1) + hess x (axis 2) (axis 2))) := by
    rw [trace (P.positive.trans hx),mul_zero,sub_zero]
  rw [ht]
  fin_cases i <;> norm_num [hess,axis,dot,Fin.add_def,Pi.single_apply] <;> ring

theorem dipole (hx : P.radius < magnitude x) :
    FieldWork.curl (potential P C b) x = Forces.external C b x := by
  funext i
  rw [field_b P C b hx,Forces.external,field,Forces.unit,Forces.dot_scale,hess,invR,invR]
  fin_cases i <;> simp [axis,dot,div_eq_mul_inv,← inv_pow] <;> ring

theorem dB (hx : P.radius < magnitude x) (i j : Fin 3) :
    d i (FieldWork.comp (FieldWork.curl (potential P C b)) j) x =
      C * first x (axis i) (axis j) b := by
  have hp := P.positive.trans hx
  have he : FieldWork.comp (FieldWork.curl (potential P C b)) j =ᶠ[𝓝 x]
      fun y => C * hess y (axis j) b := by
    filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact field_b P C b hy j
  rw [d_eq he,d_scale (hess_diff hp _ _),dHess hp]

theorem curl_b (hx : P.radius < magnitude x) :
    FieldWork.curl (FieldWork.curl (potential P C b)) x = 0 := by
  funext i
  rw [cyclic,dB P C b hx,dB P C b hx,Pi.zero_apply]
  simp only [first,dot]
  ring

theorem div_b (hx : P.radius < magnitude x) :
    BoundCurrent.div (FieldWork.curl (potential P C b)) x = 0 := by
  have hp := P.positive.trans hx
  rw [BoundCurrent.div,dB P C b hx,dB P C b hx,dB P C b hx]
  simp [first,invR,dot,axis]
  field_simp
  simp only [radius_sq,dot]
  ring

theorem coulomb (hx : P.radius < magnitude x) :
    BoundCurrent.div (potential P C b) x = 0 := by
  rw [BoundCurrent.div,dA P C b hx,dA P C b hx,dA P C b hx]
  norm_num [hess,axis,dot,Fin.add_def,Pi.single_apply]
  ring

end TriOctagon.ExteriorField
