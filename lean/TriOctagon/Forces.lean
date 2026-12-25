module

public import TriOctagon.MomentLaw
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# GM01, fixed point sources

The separation is x = Xₐ - Xᵦ. The Euclidean radius is computed with the
three-component dot product. The moments and masses are fixed in the
translation derivative. The torque test uses the infinitesimal variation
of a single dipole with the external field held fixed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Forces
open Stores MomentLaw

def unit (x : V) := (magnitude x)⁻¹ • x
def magnetic (C : ℝ) (a b x : V) :=
  C*dot a b/magnitude x^3 - 3*C*dot a x*dot b x/magnitude x^5

def potential (G C : ℝ) (a b : Source) (x : V) :=
  (-G*a.1*b.1)/magnitude x + magnetic C a.2 b.2 x

def external (C : ℝ) (b x : V) := (field 0 C (magnitude x) (unit x) (0,b)).2

theorem pair_energy (G C : ℝ) (a b : Source) (x : V) :
    potential G C a b x = energy G C (magnitude x) (unit x) a b := by
  simp only [potential,energy,magnetic,Work.gravity,unit,dot,Pi.smul_apply,smul_eq_mul,
    div_eq_mul_inv,← inv_pow]
  ring

theorem external_energy (C : ℝ) (a b x : V) :
    magnetic C a b x = -dot a (external C b x) := by
  simp only [magnetic,external,field,unit,dot,Pi.smul_apply,smul_eq_mul,
    div_eq_mul_inv,← inv_pow]
  ring

def gravity (G m n : ℝ) (x : V) := (-G*m*n / magnitude x^2) • unit x
def force (C : ℝ) (a b x : V) : V := (3*C / magnitude x^5) •
  ((dot a b - 5*dot a x*dot b x/magnitude x^2) • x + dot a x • b + dot b x • a)
def net (G C : ℝ) (a b : Source) (x : V) :=
  gravity G a.1 b.1 x + force C a.2 b.2 x

theorem dot_rate {x y : ℝ → V} {u v : V} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => dot (x s) (y s)) (dot u (y t) + dot (x t) v) t := by
  have h (i : Fin 3) := (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i)
  unfold dot
  convert ((h 0).add (h 1)).add (h 2) using 1
  ring

theorem radius_rate {x : ℝ → V} {u : V} {t : ℝ} (hx : HasDerivAt x u t)
    (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => magnitude (x s)) (dot (x t) u/magnitude (x t)) t := by
  have h := (dot_rate hx hx).sqrt (Real.sqrt_pos.mp hp).ne'
  unfold magnitude
  convert h using 1
  rw [show dot u (x t) = dot (x t) u by unfold dot; ring]
  ring

theorem fixed_rate (a : V) {x : ℝ → V} {u : V} {t : ℝ} (hx : HasDerivAt x u t) :
    HasDerivAt (fun s => dot a (x s)) (dot a u) t := by
  have h := dot_rate (hasDerivAt_const t a) hx
  simpa [dot] using h

theorem dot_scale (k : ℝ) (x y : V) : dot (k • x) y = k * dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_add (x y u : V) : dot (x+y) u = dot x u + dot y u := by
  simp only [dot,Pi.add_apply]
  ring

theorem gravity_rate (G m n : ℝ) {x : ℝ → V} {u : V} {t : ℝ}
    (hx : HasDerivAt x u t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => (-G*m*n)/magnitude (x s)) (-dot (gravity G m n (x t)) u) t := by
  convert (hasDerivAt_const t (-G*m*n)).fun_div (radius_rate hx hp) hp.ne' using 1
  rw [gravity,unit,dot_scale,dot_scale]
  field_simp
  ring

theorem magnetic_rate (C : ℝ) (a b : V) {x : ℝ → V} {u : V} {t : ℝ}
    (hx : HasDerivAt x u t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => magnetic C a b (x s)) (-dot (force C a b (x t)) u) t := by
  have hr := radius_rate hx hp
  have h₁ := (hasDerivAt_const t (C*dot a b)).fun_div (hr.pow 3) (pow_ne_zero _ hp.ne')
  have h₂ := (((fixed_rate a hx).const_mul (3*C)).mul (fixed_rate b hx)).fun_div
    (hr.pow 5) (pow_ne_zero _ hp.ne')
  convert h₁.sub h₂ using 1
  · rfl
  norm_num [force,dot_scale,dot_add,Pi.mul_apply]
  field_simp
  ring

theorem dipole_force (C : ℝ) (a b : V) {x : ℝ → V} {u : V} {t : ℝ}
    (hx : HasDerivAt x u t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => dot a (external C b (x s))) (dot (force C a b (x t)) u) t := by
  simpa only [external_energy, neg_neg] using (magnetic_rate C a b hx hp).fun_neg

theorem pair_rate (G C : ℝ) (a b : Source) {x : ℝ → V} {u : V} {t : ℝ}
    (hx : HasDerivAt x u t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => potential G C a b (x s)) (-dot (net G C a b (x t)) u) t := by
  rw [net,dot_add,neg_add]
  exact (gravity_rate G a.1 b.1 hx hp).add (magnetic_rate C a.2 b.2 hx hp)

def cross (x y : V) : V := ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

theorem torque (C : ℝ) (b x ω : V) {a : ℝ → V} {t : ℝ}
    (ha : HasDerivAt a (cross ω (a t)) t) :
    HasDerivAt (fun s => magnetic C (a s) b x) (-dot (cross (a t) (external C b x)) ω) t := by
  simp_rw [external_energy]
  convert (dot_rate ha (hasDerivAt_const t (external C b x))).fun_neg using 1
  norm_num [dot,cross]
  ring

def velocity (m : ℝ) (p : V) := m⁻¹ • p
def kinetic (m : ℝ) (p : V) := dot p p / (2*m)

theorem kinetic_rate (m : ℝ) {p : ℝ → V} {F : V} {t : ℝ} (hp : HasDerivAt p F t) :
    HasDerivAt (fun s => kinetic m (p s)) (dot F (velocity m (p t))) t := by
  convert (dot_rate hp hp).div_const (2*m) using 1
  · rfl
  simp only [velocity,dot,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]
  ring

section Many
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def balance (edges : Finset (ι × ι)) (F : ι × ι → V) (i : ι) : V :=
  ∑ e ∈ edges, ((if e.1 = i then F e else 0) - (if e.2 = i then F e else 0))

theorem exchange_power (edges : Finset (ι × ι)) (F : ι × ι → V) (v : ι → V) :
    ∑ i, dot (balance edges F i) (v i) = ∑ e ∈ edges, dot (F e) (v e.1 - v e.2) := by
  have h (i : ι) : dot (balance edges F i) (v i) =
      ∑ e ∈ edges, ((if e.1 = i then dot (F e) (v i) else 0) -
        (if e.2 = i then dot (F e) (v i) else 0)) := by
    unfold balance
    generalize edges = E
    induction E using Finset.induction_on with
    | empty => simp [dot]
    | insert e E he ih =>
      rw [Finset.sum_insert he,Finset.sum_insert he,dot_add,ih]
      split_ifs <;> simp [dot]
      ring
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [Finset.sum_sub_distrib,dot]
  ring

variable (G C : ℝ) (edges : Finset (ι × ι)) (a : ι → Source) (X P : ι → ℝ → V)

def separation (e : ι × ι) (t : ℝ) := X e.1 t - X e.2 t
def forces (t : ℝ) (e : ι × ι) := net G C (a e.1) (a e.2) (separation X e t)

def mechanical (t : ℝ) :=
  (∑ i, kinetic (a i).1 (P i t)) +
    ∑ e ∈ edges, potential G C (a e.1) (a e.2) (separation X e t)

/-- Use each unordered pair once in edges. External orientation constraints do no work here. -/
structure Motion (t : ℝ) : Prop where
  mass_pos : ∀ i, 0 < (a i).1
  apart : ∀ e ∈ edges, 0 < magnitude (separation X e t)
  position : ∀ i, HasDerivAt (X i) (velocity (a i).1 (P i t)) t
  momentum : ∀ i, HasDerivAt (P i) (balance edges (forces G C a X t) i) t

theorem mechanical_rate {t : ℝ} (h : Motion G C edges a X P t) :
    HasDerivAt (mechanical G C edges a X P) 0 t := by
  let v := fun i => velocity (a i).1 (P i t)
  let F := forces G C a X t
  have h₁ : HasDerivAt (fun s => ∑ i, kinetic (a i).1 (P i s))
      (∑ i, dot (balance edges F i) (v i)) t :=
    HasDerivAt.fun_sum fun i _ => kinetic_rate _ (h.momentum i)
  have h₂ : HasDerivAt
      (fun s => ∑ e ∈ edges, potential G C (a e.1) (a e.2) (separation X e s))
      (∑ e ∈ edges, -dot (F e) (v e.1 - v e.2)) t := by
    apply HasDerivAt.fun_sum
    intro e he
    have hd : HasDerivAt (separation X e) (v e.1 - v e.2) t :=
      (h.position e.1).sub (h.position e.2)
    exact pair_rate G C (a e.1) (a e.2) hd (h.apart e he)
  have hs := h₁.add h₂
  rw [exchange_power, Finset.sum_neg_distrib, add_neg_cancel] at hs
  exact hs

theorem conserved {s t : ℝ} (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, Motion G C edges a X P u) :
    mechanical G C edges a X P t = mechanical G C edges a X P s := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc s t) := mechanical_rate G C edges a X P (h u hu)
  exact constant_of_has_deriv_right_zero (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Set.mem_Icc_of_Ico hu)).hasDerivWithinAt) t ⟨hst,le_rfl⟩

end Many

end TriOctagon.Forces
