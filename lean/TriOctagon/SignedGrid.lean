module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# January signed grid

SRG Signed Grid Reachability §§2, 6–10. Exact 1×1 and 1×2 experiments,
with independent positive gains. Small explicit first inputs suffice
for sharpness, so the proof does not assume the global inverse theorem.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.SignedGrid

def u := Real.exp (-10)
def v := Real.exp 10
def eps : ℝ := 1 / 1000000
def f := u - eps
def h (x : ℝ) := Real.tanh x / 10

def cap (r : ℝ) := min v (max u (r + eps))
def compress (q : ℝ) := if q = 0 then 0 else if 0 < q then cap q else -cap (-q)

/-- Site with incoming value x and two incidences from the site carrying y. -/
def p (x y : ℝ) := 13*x/18 + 5*y/18 + h x
def step (m x y : ℝ) := compress (m * p x y)
def single (m x : ℝ) := step m x x

def A := 13*u/18 + h u
def B := 5*u/18
def D := 4*u/9 + h u

variable {x y m m₁ m₂ : ℝ}

theorem stencil (x y : ℝ) :
    x + (1/20) * ((x+x-2*x) + (25/9) * (y+y-2*x)) + h x = p x y := by
  unfold p
  ring

theorem u_pos : 0 < u := Real.exp_pos _
theorem eps_pos : 0 < eps := by unfold eps; norm_num
theorem u_lt_v : u < v := Real.exp_lt_exp.mpr (by norm_num)

/-- Direct lower bound via exp(−10) = exp(−1/6)^60. -/
theorem u_bound : 1/59049 < u := by
  have h0 : (5:ℝ)/6 ≤ Real.exp (-1/6) := by
    linarith only [Real.add_one_le_exp (-1/6)]
  have hp := pow_le_pow_left₀ (by norm_num) h0 60
  rw [← Real.exp_natCast_mul, show ((60:ℕ):ℝ)*(-1/6) = -10 by norm_num] at hp
  exact lt_of_lt_of_le (by norm_num) hp

theorem f_pos : 0 < f := by unfold f eps; linarith only [u_bound]

@[simp] theorem h_zero : h 0 = 0 := by simp [h]
@[simp] theorem h_neg (x : ℝ) : h (-x) = -h x := by simp [h, neg_div]

theorem h_mono : Monotone h := by
  intro x y hxy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul (Real.exp_le_exp.mpr hxy) (Real.exp_le_exp.mpr (neg_le_neg hxy))
    (Real.exp_pos _).le (Real.exp_pos _).le
  linarith only [he]

theorem h_nonneg (hx : 0 ≤ x) : 0 ≤ h x := by
  simpa only [h_zero] using h_mono hx

theorem h_nonpos (hx : x ≤ 0) : h x ≤ 0 := by
  simpa only [h_zero] using h_mono hx

/-- The coarse bound tanh x ≤ 2x suffices for the margin and the small inputs. -/
theorem h_bound (hx : 0 ≤ x) : h x ≤ x/5 := by
  have he : Real.exp (-x) = Real.exp x * Real.exp (-(2*x)) := by
    rw [← Real.exp_add, show x + -(2*x) = -x by ring]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*x))) (Real.exp_pos x).le
  rw [← he] at ht
  rw [h, Real.tanh_eq, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
  linarith only [ht, mul_nonneg hx (Real.exp_pos (-x)).le]

theorem threshold_order : 0 < B ∧ B < D ∧ D < A ∧ A < f ∧ f < u + h u := by
  unfold A B D f eps
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [u_bound, h_nonneg u_pos.le, h_bound u_pos.le]

theorem A_pos : 0 < A := by
  obtain ⟨hb, hbd, hda, _⟩ := threshold_order
  exact hb.trans (hbd.trans hda)

theorem D_pos : 0 < D := threshold_order.1.trans threshold_order.2.1

/-! ## Signed compression -/

theorem cap_bounds (x : ℝ) : u ≤ cap x ∧ cap x ≤ v :=
  ⟨le_min u_lt_v.le (le_max_left _ _), min_le_left _ _⟩

theorem cap_floor (x : ℝ) : cap x = u ↔ x ≤ f := by
  unfold cap f
  rw [le_sub_iff_add_le]
  constructor
  · intro he
    have hm := min_le_iff.mp he.le
    have hq := hm.resolve_left u_lt_v.not_ge
    exact (max_le_iff.mp hq).2
  · intro hq
    rw [max_eq_left hq, min_eq_right u_lt_v.le]

@[simp] theorem compress_zero : compress 0 = 0 := by simp [compress]

@[simp] theorem compress_neg (x : ℝ) : compress (-x) = -compress x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [compress, hx.ne, hx.not_gt, neg_pos.mpr hx]
  · simp [hx]
  · simp [compress, hx.ne', hx, (neg_neg_of_pos hx).not_gt]

theorem positive_floor (x : ℝ) : compress x = u ↔ 0 < x ∧ x ≤ f := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [compress, ite_eq_right hx.ne, ite_eq_right hx.not_gt]
    have h := (cap_bounds (-x)).1
    exact iff_of_false (by linarith only [h, u_pos]) (fun hp => hx.not_gt hp.1)
  · simp [hx, u_pos.ne]
  · simp [compress, hx.ne', hx, cap_floor]

theorem negative_floor (x : ℝ) : compress x = -u ↔ 0 < -x ∧ -x ≤ f := by
  rw [← positive_floor, compress_neg, neg_eq_iff_eq_neg]

theorem positive_gap (hx : 0 < compress x) : u ≤ compress x := by
  by_cases h0 : x = 0
  · simp [h0] at hx
  by_cases hp : 0 < x
  · rw [compress, ite_eq_right h0, ite_eq_left hp]
    exact (cap_bounds x).1
  · rw [compress, ite_eq_right h0, ite_eq_right hp] at hx
    linarith only [hx, (cap_bounds (-x)).1, u_pos]

theorem negative_gap (hx : compress x < 0) : compress x ≤ -u := by
  have h := positive_gap (x := -x) (by rw [compress_neg]; exact neg_pos.mpr hx)
  rw [compress_neg] at h
  linarith only [h]

theorem step_floor (hm : 0 < m) (x y : ℝ) :
    step m x y = u ↔ 0 < p x y ∧ m * p x y ≤ f := by
  rw [step, positive_floor, mul_pos_iff_of_pos_left hm]

theorem step_neg_floor (hm : 0 < m) (x y : ℝ) :
    step m x y = -u ↔ p x y < 0 ∧ m * (-p x y) ≤ f := by
  rw [step, negative_floor, ← mul_neg, mul_pos_iff_of_pos_left hm, neg_pos]

@[simp] theorem p_self (x : ℝ) : p x x = x + h x := by unfold p; ring
@[simp] theorem p_neg (x y : ℝ) : p (-x) (-y) = -p x y := by
  rw [p, p, h_neg]
  ring

@[simp] theorem step_neg (m x y : ℝ) : step m (-x) (-y) = -step m x y := by
  rw [step, p_neg, mul_neg, compress_neg, step]

theorem p_left : p u 0 = A := by simp [p, A]
theorem p_right : p 0 u = B := by simp [p, B]
theorem p_opposed : p u (-u) = D := by unfold D p; ring

/-! ## Explicit first-pass inputs -/

/-- Scale small enough to reach the floor at any positive first gain. -/
def q (m : ℝ) := f / (10 * m)

/-- The second site's precompression vanishes at (cancel t, −t). -/
def cancel (t : ℝ) := (13*t + 18*h t) / 5

theorem cancellation (t : ℝ) : p (-t) (cancel t) = 0 := by
  rw [p, h_neg, cancel]
  ring

theorem q_pos (hm : 0 < m) : 0 < q m := div_pos f_pos (by positivity)

private theorem small_capture (hm : 0 < m) (hp : 0 < p x y) (hq : p x y ≤ 10 * q m) :
    step m x y = u := by
  rw [step_floor hm]
  refine ⟨hp, (mul_le_mul_of_nonneg_left hq hm.le).trans ?_⟩
  exact le_of_eq (by unfold q; field_simp)

theorem single_input (hm : 0 < m) : single m (q m) = u := by
  have hq := q_pos hm
  apply small_capture hm <;> rw [p_self] <;>
    linarith only [hq, h_nonneg hq.le, h_bound hq.le]

theorem same_input (hm : 0 < m) :
    step m (cancel (q m)) (-q m) = u ∧ step m (-q m) (cancel (q m)) = 0 := by
  have hq := q_pos hm
  have hc : 0 < cancel (q m) := by
    unfold cancel
    linarith only [hq, h_nonneg hq.le]
  have hr : 5 * cancel (q m) = 13 * q m + 18 * h (q m) := by unfold cancel; ring
  constructor
  · apply small_capture hm <;> unfold p <;>
      linarith only [hr, hq, h_nonneg hq.le, h_bound hq.le, h_nonneg hc.le, h_bound hc.le]
  · simp [step, cancellation]

theorem opposite_input (hm : 0 < m) :
    step m (q m) (-q m) = u ∧ step m (-q m) (q m) = -u := by
  have hq := q_pos hm
  have he : step m (q m) (-q m) = u := by
    apply small_capture hm <;> unfold p <;>
      linarith only [hq, h_nonneg hq.le, h_bound hq.le]
  refine ⟨he, ?_⟩
  simpa only [neg_neg, he] using step_neg m (q m) (-q m)

/-! ## Sharp thresholds -/

theorem singleton_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (∃ x, single m₂ (single m₁ x) = u) ↔ m₂ ≤ f / (u + h u) := by
  have hp := add_pos_of_pos_of_nonneg u_pos (h_nonneg u_pos.le)
  rw [le_div_iff₀ hp]
  constructor
  · rintro ⟨x, hh⟩
    change step m₂ (single m₁ x) (single m₁ x) = u at hh
    rw [step_floor h₂, p_self] at hh
    have hx : 0 < single m₁ x := by
      by_contra! hle
      exact hh.1.not_ge (add_nonpos hle (h_nonpos hle))
    have hu : u ≤ single m₁ x := positive_gap hx
    exact (mul_le_mul_of_nonneg_left (add_le_add hu (h_mono hu)) h₂.le).trans hh.2
  · intro hle
    use q m₁
    rw [single_input h₁, single, step_floor h₂, p_self]
    exact ⟨hp, hle⟩

/-- First site positive. The other may be negative, zero or positive.
Its gap and positive output exclude cancellation below A. -/
private theorem same_lower (hx : u ≤ x) (hy : y < 0 → y ≤ -u)
    (hp : 0 < p y x) : A ≤ p x y := by
  unfold A p
  rcases lt_or_ge y 0 with hn | hn
  · unfold p at hp
    linarith only [hp, hy hn, h_nonpos hn.le, h_mono hx, u_pos]
  · linarith only [hn, hx, h_mono hx]

theorem same_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (∃ x y, step m₂ (step m₁ x y) (step m₁ y x) = u ∧
      step m₂ (step m₁ y x) (step m₁ x y) = u) ↔ m₂ ≤ f / A := by
  rw [le_div_iff₀ A_pos]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    rw [step_floor h₂] at hx hy
    by_cases hp : 0 < step m₁ x y
    · have hl := same_lower (positive_gap hp) negative_gap hy.1
      exact (mul_le_mul_of_nonneg_left hl h₂.le).trans hx.2
    · have hn := le_of_not_gt hp
      have hp' : 0 < step m₁ y x := by
        by_contra! hle
        have h0 := hx.1
        unfold p at h0
        linarith only [h0, hn, hle, h_nonpos hn]
      have hl := same_lower (positive_gap hp') negative_gap hx.1
      exact (mul_le_mul_of_nonneg_left hl h₂.le).trans hy.2
  · intro hle
    obtain ⟨ha, hb⟩ := same_input h₁
    use cancel (q m₁), -q m₁
    rw [ha, hb, step_floor h₂, step_floor h₂, p_left, p_right]
    have hba := threshold_order.2.1.trans threshold_order.2.2.1
    exact ⟨⟨A_pos, hle⟩, threshold_order.1, (mul_le_mul_of_nonneg_left hba.le h₂.le).trans hle⟩

private theorem opposite_signs (hp : 0 < p x y) (hn : p y x < 0) :
    0 < x ∧ y < 0 := by
  unfold p at hp hn
  have hlt : y < x := by
    by_contra! hle
    linarith only [hp, hn, hle, h_mono hle]
  constructor
  · by_contra! hle
    linarith only [hp, hlt, hle, h_nonpos hle]
  · by_contra! hle
    linarith only [hn, hlt, hle, h_nonneg hle]

/-- The lower bound applies to every successful intermediate. Equal
magnitudes are used for the witness only. -/
theorem opposite_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (∃ x y, step m₂ (step m₁ x y) (step m₁ y x) = u ∧
      step m₂ (step m₁ y x) (step m₁ x y) = -u) ↔ m₂ ≤ f / D := by
  rw [le_div_iff₀ D_pos]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    rw [step_floor h₂] at hx
    rw [step_neg_floor h₂] at hy
    obtain ⟨hp, hn⟩ := opposite_signs hx.1 hy.1
    have hu : u ≤ step m₁ x y := positive_gap hp
    have hv : step m₁ y x ≤ -u := negative_gap hn
    have hh := h_mono hv
    rw [h_neg] at hh
    have hbound : 2*D ≤ p (step m₁ x y) (step m₁ y x) - p (step m₁ y x) (step m₁ x y) := by
      unfold D p
      linarith only [hu, hv, hh, h_mono hu]
    linarith only [mul_le_mul_of_nonneg_left hbound h₂.le, hx.2, hy.2]
  · intro hle
    obtain ⟨ha, hb⟩ := opposite_input h₁
    use q m₁, -q m₁
    have hp : p (-u) u = -D := by simpa only [neg_neg, p_opposed] using p_neg u (-u)
    rw [ha, hb, step_floor h₂, step_neg_floor h₂, p_opposed, hp, neg_neg]
    exact ⟨⟨D_pos, hle⟩, neg_neg_of_pos D_pos, hle⟩

/-! ## Unit-gain handoff and continuation controls -/

theorem unit_handoff :
    step 1 u 0 = u ∧ step 1 0 u = u ∧ step 1 u u ≠ u ∧
    step 1 u (-u) = u ∧ step 1 (-u) u = -u := by
  obtain ⟨hb,hbd,hda,haf,hfu⟩ := threshold_order
  have hp : p (-u) u = -D := by simpa only [neg_neg, p_opposed] using p_neg u (-u)
  simp only [step_floor zero_lt_one, step_neg_floor zero_lt_one, one_mul,
    p_left, p_right, p_opposed, hp, neg_neg]
  have hdf := hda.trans haf
  refine ⟨⟨A_pos, haf.le⟩, ⟨hb, (hbd.trans hdf).le⟩, ?_,
    ⟨D_pos, hdf.le⟩, neg_neg_of_pos D_pos, hdf.le⟩
  intro h
  rw [step_floor zero_lt_one, p_self, one_mul] at h
  exact hfu.not_ge h.2

theorem above_floor : u < step 1 u u := by
  have hp := add_pos_of_pos_of_nonneg u_pos (h_nonneg u_pos.le)
  rw [step, one_mul, p_self, compress, ite_eq_right hp.ne', ite_eq_left hp, cap]
  exact lt_min u_lt_v (lt_max_of_lt_right (by linarith only [h_nonneg u_pos.le, eps_pos]))

/-- A positive perturbation inside the floor interval spoils this
specific witness, although the same-sign existence theorem still holds. -/
theorem break_zero {r : ℝ} (hr : 0 < r) (hrf : r ≤ f) :
    compress r = u ∧ step 1 u (compress r) ≠ u := by
  have hc := (positive_floor r).mpr ⟨hr, hrf⟩
  exact ⟨hc, by rw [hc]; exact unit_handoff.2.2.1⟩

/-- Exact signs of the two perturbations offered by the observer. -/
theorem perturbations :
    let r := f / 10^12
    compress r = u ∧ step 1 u (compress r) ≠ u ∧
    compress (-r) = -u ∧ step 1 u (compress (-r)) = u ∧ step 1 (compress (-r)) u = -u := by
  have hr : 0 < f/10^12 := div_pos f_pos (by norm_num)
  obtain ⟨hc, hb⟩ := break_zero hr (by linarith only [f_pos])
  refine ⟨hc, hb, ?_⟩
  simp only [compress_neg, hc, true_and]
  exact unit_handoff.2.2.2

theorem gain_order :
    f / (u + h u) < 1 ∧ 1 < f / A ∧ f / A < f / D := by
  obtain ⟨_, _, hda, haf, hfu⟩ := threshold_order
  rw [div_lt_one (f_pos.trans hfu), one_lt_div A_pos, div_lt_div_iff₀ A_pos D_pos]
  exact ⟨hfu, haf, mul_lt_mul_of_pos_left hda f_pos⟩

end TriOctagon.SignedGrid
