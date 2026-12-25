module

public import TriOctagon.DiskBundle

/-!
# GM06 C16. Two separate effects of a translated source disk

First estimate the Hessian at the distinct source center. Then integrate
the Taylor remainder about that center using the true source radius.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Translation
open Stores Green DiskSource NewtonKernel MomentLaw Real Set

def offset (R ℓ : ℝ) (z h : V) := R • z + ℓ • h

theorem extend {x z u : V} (hz : dot z z = 1) (hu : dot u u = 1) {r : ℝ} (hr : 0 ≤ r) :
    dot z x - r ≤ dot z (x + r • u) := by
  have he : dot z (x + r • u) = dot z x + r*dot z u := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  have h := project hz u
  rw [magnitude,hu,sqrt_one] at h
  nlinarith [(abs_le.mp h).1]

theorem shift {z h : V} (hz : dot z z = 1) (hh : dot h h = 1)
    {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    R-t ≤ dot z (offset R t z h) := by
  have he : dot z (R • z) = R := by
    rw [show dot z (R • z) = R * dot z z by simp only [dot,Pi.smul_apply,smul_eq_mul]; ring,hz,mul_one]
  exact (show R-t = dot z (R • z)-t by rw [he]).le.trans (extend hz hh ht)

theorem vertical {x z : V} (hz : dot z z = 1) : dot z x ≤ magnitude x :=
  (le_abs_self _).trans (project hz x)

theorem translated {R ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hR : ℓ < R)
    {z h n y : V} (hz : dot z z = 1) (hh : dot h h = 1)
    (hn : dot n n = 1) (hy : dot y y = 1) :
    |hess (offset R ℓ z h) n y - hess (R • z) n y| ≤ 24/(R-ℓ)^4 * ℓ := by
  have hp := sub_pos.mpr hR
  have ho (t : ℝ) (ht : t ∈ Icc 0 ℓ) : R-ℓ ≤ magnitude (offset R t z h) :=
    (sub_le_sub_left ht.2 R).trans ((shift hz hh ht.1 R).trans (vertical hz))
  have hd (t : ℝ) : HasDerivAt (fun s => offset R s z h) h t := by
    simpa [offset] using ((hasDerivAt_id' t).smul_const h).const_add (R • z)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => hess (offset R s z h) n y) (f' := fun s => first (offset R s z h) h n y)
    (C := 24/(R-ℓ)^4) (a := 0) (b := ℓ)
    (fun t ht => (first_rate n y (hd t) (hp.trans_le (ho t ht))).hasDerivWithinAt)
    (fun t ht => by
      have he := ho t (Ico_subset_Icc_self ht)
      have hb := first_bound (hp.trans_le he) hn hy h
      rw [show magnitude h = 1 by simp [magnitude,hh],mul_one] at hb
      rw [Real.norm_eq_abs]
      exact hb.trans (div_le_div₀ (by norm_num) le_rfl (by positivity)
        (pow_le_pow_left₀ hp.le he _))) ℓ ⟨hℓ,le_rfl⟩
  simpa [Real.norm_eq_abs,offset] using hm

structure Frame where
  dir : ℝ → V
  speed : ∀ θ, dot (dir θ) (dir θ) = 1
  turn : ∀ θ, dir θ = cos θ • dir 0 + sin θ • dir (π/2)

def values (X n y : V) (A : Frame) (r θ : ℝ) :=
  hess (X + r • A.dir θ) n y

theorem centered {X n y : V} (A : Frame) {a δ : ℝ} (ha : 0 < a)
    (hd : 0 < δ) (hn : dot n n = 1) (hy : dot y y = 1)
    (hs : ∀ r ∈ Icc 0 a, ∀ θ, δ ≤ magnitude (X + r • A.dir θ))
    (hi : Good a (values X n y A)) :
    |disk a (values X n y A) - π*a^2*hess X n y| ≤ π*(24/δ^5)*a^4/4 := by
  let D := fun (r θ : ℝ) => first (X + r • A.dir θ) (A.dir θ) n y
  let E := fun (r θ : ℝ) => KernBound.form (Forces.unit (X + r • A.dir θ)) (A.dir θ) n y /
    magnitude (X + r • A.dir θ)^5
  have hx (r θ : ℝ) : HasDerivAt (fun s : ℝ => X + s • A.dir θ) (A.dir θ) r := by
    simpa using ((hasDerivAt_id' r).smul_const (A.dir θ)).const_add X
  have hr : DiskAverage.Regular (values X n y A) D E a (hess X n y)
      (first X (A.dir 0) n y) (first X (A.dir (π/2)) n y) (24/δ^5) := by
    refine ⟨by simp [values],?_,fun θ _ r hr => first_rate n y (hx r θ)
      (hd.trans_le (hs r hr θ)),fun θ _ r hr => second_rate n y (hx r θ)
      (hd.trans_le (hs r hr θ)),?_,hi.row,hi.radial⟩
    · intro θ _
      simp only [D,zero_smul,add_zero,A.turn θ,DiskAverage.tilt]
      have h (x u v : V) : dot x (cos θ • u + sin θ • v) =
          cos θ * dot x u + sin θ * dot x v := by
        simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      unfold first
      rw [h,Forces.dot_add,Forces.dot_add]
      simp only [Forces.dot_scale]
      ring
    · intro θ _ r hr
      have hx' := hs r hr θ
      have hb := KernBound.bilinear (unit_sq (hd.trans_le hx')) hn hy (A.dir θ)
      rw [A.speed,mul_one] at hb
      unfold E
      rw [abs_div,abs_of_pos (pow_pos (hd.trans_le hx') 5)]
      exact div_le_div₀ (by norm_num) hb (by positivity) (pow_le_pow_left₀ hd.le hx' _)
  exact DiskAverage.disk_bound hr ha

end TriOctagon.Translation
