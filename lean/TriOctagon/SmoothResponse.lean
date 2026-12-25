module

public import TriOctagon.NewtonFields
public import TriOctagon.MassTest

/-! E10 for arbitrary smooth external fields, with a frozen source. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FrozenTest
open Stores Decay FieldWork Forces NewtonProof

def energy (m : ℝ) (Φ : Scalar) (H : Vector) (x a : V) := m*Φ x - dot a (H x)
def magneticForce (H : Vector) (x a : V) := grad (fun z => dot a (H z)) x
def totalForce (m : ℝ) (Φ : Scalar) (H : Vector) (x a : V) :=
  (-m) • grad Φ x + magneticForce H x a

theorem resolve (f : Scalar) (x v : V) : fderiv ℝ f x v = dot (grad f x) v := by
  have e : v = v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 := by
    ext i
    fin_cases i <;> simp [axis]
  calc
    _ = fderiv ℝ f x (v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2) := congrArg _ e
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul,dot,grad,d]; ring

theorem path {f : Scalar} {q : ℝ → V} {t : ℝ} {v : V}
    (hf : DifferentiableAt ℝ f (q t)) (hq : HasDerivAt q v t) :
    HasDerivAt (fun r => f (q r)) (dot (grad f (q t)) v) t :=
  (resolve _ _ _) ▸ hf.hasFDerivAt.comp_hasDerivAt t hq

theorem moment_part {H : Vector} {x : V} (h : DifferentiableAt ℝ H x) (v a : V) :
    dot (magneticForce H x a) v = dot a (fderiv ℝ H x v) := by
  let q : ℝ → V := fun t => x+t • v
  have he : q 0 = x := by simp [q]
  have hd : HasDerivAt q v 0 := by
    simpa [q] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hf : DifferentiableAt ℝ H (q 0) := he.symm ▸ h
  have hc (i : Fin 3) := differentiableAt_pi.mp hf i
  have hs : DifferentiableAt ℝ (fun z => dot a (H z)) (q 0) :=
    (((hc 0).const_mul _).add ((hc 1).const_mul _)).add ((hc 2).const_mul _)
  have ha := (path hs hd).unique (fixed_rate a (hf.hasFDerivAt.comp_hasDerivAt 0 hd))
  rwa [he] at ha

theorem virtual {H : Vector} {Φ : Scalar} {q a : ℝ → V} {v ω : V} {t : ℝ}
    (m : ℝ) (hg : DifferentiableAt ℝ Φ (q t)) (hm : DifferentiableAt ℝ H (q t))
    (hq : HasDerivAt q v t) (ha : HasDerivAt a (cross ω (a t)) t) :
    HasDerivAt (fun s => energy m Φ H (q s) (a s))
      (-(dot (totalForce m Φ H (q t) (a t)) v + dot (cross (a t) (H (q t))) ω)) t := by
  have h := Accounting.virtual_work m (G:=(fderiv ℝ H (q t)).toLinearMap)
    (path hg hq) (hm.hasFDerivAt.comp_hasDerivAt t hq) ha
  convert h using 1 <;> try rfl
  rw [totalForce,dot_add,dot_scale,moment_part hm]
  simp only [ContinuousLinearMap.coe_coe, Function.comp_apply]
  ring

theorem external {G μ : ℝ} {ρ Φ : Scalar} {M H : Vector}
    (hg : Gravity G ρ Φ) (hm : Magnetic μ M H)
    {q a : ℝ → V} {v ω : V} {t : ℝ} (m : ℝ)
    (hq : HasDerivAt q v t) (ha : HasDerivAt a (cross ω (a t)) t) :
    HasDerivAt (fun s => energy m Φ H (q s) (a s))
      (-(dot (totalForce m Φ H (q t) (a t)) v + dot (cross (a t) (H (q t))) ω)) t :=
  virtual m (hg.regular.differentiable (by simp) _)
    (differentiableAt_pi.mpr fun i => (hm.regular i).differentiable (by simp) _) hq ha

end TriOctagon.FrozenTest
