module

public import TriOctagon.LoopWork

/-! C1/RX and WT under the characteristic mild-solution formulas.
The mean functional acts on the circulating (second) component only. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CarrierMean
open MeasureTheory intervalIntegral Shell
open scoped Real

def avg (L : ℝ) (f : ℝ → ℝ) := (∫ x in (0:ℝ)..L, f x)/L

theorem translate {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L) (d : ℝ) :
    avg L (fun s => f (s+d)) = avg L f := by
  unfold avg
  rw [integral_comp_add_right,zero_add,add_comm L d,hf.intervalIntegral_add_eq d 0,zero_add]

theorem free (R : Recirc.Loop) (t : ℝ) :
    (avg R.L (fun s => R.right t s) - avg R.L (fun s => R.left t s))/Real.sqrt 2 =
    (avg R.L R.plus - avg R.L R.minus)/Real.sqrt 2 := by
  simpa only [Recirc.Loop.right,Recirc.Loop.left,sub_eq_add_neg] using
    congrArg₂ (fun a b : ℝ => (a-b)/Real.sqrt 2) (translate R.plus_period (-(R.c*t)))
      (translate R.minus_period (R.c*t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (M : E →L[ℝ] ℝ) (U : ℝ → E → E)

/-- M is a bounded spatial mean. U acts by free translation on the two
characteristics. The inherited source has a zero second component. -/
theorem inherited (hU : ∀ d y, M (U d y) = M y) (x : E) (t : ℝ) (f : ℝ → E)
    (hf : ∀ s, M (f s) = 0)
    (hi : IntervalIntegrable (fun s => U (t-s) (f s)) volume 0 t) :
    M (U t x + ∫ s in (0:ℝ)..t, U (t-s) (f s)) = M x := by
  rw [map_add,hU,← M.intervalIntegral_comp_comm hi]
  simp [hU,hf]

omit [CompleteSpace E] in
theorem empty (run : ℕ → E) (h₀ : run 0 = 0)
    (h : ∀ i, M (run (i+1)) = M (run i)) (n : ℕ) : M (run n) = 0 := by
  induction n with
  | zero => simp [h₀]
  | succ i ih => exact (h i).trans ih

theorem circle (t a r : ℝ) :
    cross (a*Real.cos t,a*Real.sin t,0) (-r*Real.sin t,r*Real.cos t,0) = (0,0,a*r) := by
  simp [cross]
  linear_combination a*r*Real.sin_sq_add_cos_sq t

theorem moment {a : ℝ} (ha : 0 < a) (r : ℝ → ℝ) :
    (∫ s in (0:ℝ)..2*π*a, a*r s)/2 = π*a^2 * avg (2*π*a) r := by
  rw [intervalIntegral.integral_const_mul,avg]
  field_simp

omit [CompleteSpace E] in
/-- In co-moving coordinates the mean is unchanged by translation.
Here M returns the spatial integral and B is the integral over the joint domain. -/
theorem loaded_rate {v : ℝ → E} {j : ℝ → ℝ} {t κ L B A : ℝ} {src b : E}
    (hm : ∀ s, M (v s) = L*j s)
    (hs : M src = 0) (hb : M b = B/Real.sqrt A)
    (hd : HasDerivAt v (src - κ^2 • v t + (Real.sqrt 2*κ) • b) t) :
    HasDerivAt (fun s => L*j s) (-(κ^2)*(L*j t)+Real.sqrt 2*κ/Real.sqrt A*B) t := by
  have h := M.hasFDerivAt.comp_hasDerivAt t hd
  simp only [Function.comp_def,map_add,map_sub,map_smul,smul_eq_mul,hm,hs,hb,zero_sub] at h
  convert h using 1
  ring

theorem return_sensitive {κ A : ℝ} (hk : 0 < κ) (ha : 0 < A) (p q r : ℝ) :
    (r + Real.sqrt 2*κ/Real.sqrt A*p = r + Real.sqrt 2*κ/Real.sqrt A*q) ↔ p = q :=
  by rw [add_right_inj,mul_right_inj' (by positivity)]

def decay (κ d : ℝ) := Real.exp (-(κ^2)*d)

def loaded (U : ℝ → E → E) (x : E) (κ t : ℝ) (f b : ℝ → E) :=
  decay κ t • U t x + ∫ s in (0:ℝ)..t,
    decay κ (t-s) • U (t-s) (f s + (Real.sqrt 2*κ) • b s)

/-- b is the projected return J* b. Its signed spatial mean, not the
total returning power, enters this variation-of-constants formula. -/
theorem history (hU : ∀ d y, M (U d y) = M y) (x : E) (κ t : ℝ) (f b : ℝ → E)
    (hf : ∀ s, M (f s) = 0)
    (hi : IntervalIntegrable (fun s => decay κ (t-s) •
      U (t-s) (f s + (Real.sqrt 2*κ) • b s)) volume 0 t) :
    M (loaded U x κ t f b) = decay κ t * M x +
      ∫ s in (0:ℝ)..t, decay κ (t-s)*(Real.sqrt 2*κ*M (b s)) := by
  rw [loaded,map_add,← M.intervalIntegral_comp_comm hi]
  simp [map_smul,hU,hf]

theorem roundtrip (θ₀ θ t : ℝ) (hl : θ₀ ≤ θ) (ht : t < 2*θ₀)
    (d : ℝ → ℝ) (hd : ∀ s, 0 ≤ s → s < θ₀ → d s = 0) :
    (if θ ≤ t then d (t-θ) else 0) = 0 := by
  split
  · exact hd _ (by linarith) (by linarith)
  · rfl

theorem startup (hU : ∀ d y, M (U d y) = M y) {t θ₀ : ℝ} (ht : 0 ≤ t)
    (hu : t < 2*θ₀) (κ : ℝ) (f b : ℝ → E) (hf : ∀ s, M (f s) = 0)
    (hb : ∀ᵐ s ∂volume, 0 ≤ s → s < 2*θ₀ → M (b s) = 0)
    (hi : IntervalIntegrable (fun s => decay κ (t-s) •
      U (t-s) (f s + (Real.sqrt 2*κ) • b s)) volume 0 t) :
    M (loaded U 0 κ t f b) = 0 := by
  rw [history M U hU _ _ _ _ _ hf hi,map_zero,mul_zero,zero_add]
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a := (0:ℝ)) (b := t) (μ := volume) (E := ℝ))
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hb] with s hs
  intro h
  rw [Set.uIoc_of_le ht] at h
  simp [hs h.1.le (lt_of_le_of_lt h.2 hu)]

end TriOctagon.CarrierMean
