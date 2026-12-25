module

public import TriOctagon.AxialGrid

/-! A posteriori bounds for successful AX01 area entries under nearest
rounding. The unit q is 2⁻¹⁰⁷⁴ for binary64. The acceptance hypotheses
exclude underflow to a false zero and nonzero subnormal outputs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid
open AxialLedger Readouts

variable {q : ℝ} {R : ℝ → ℝ}

def Accepted (q : ℝ) (R : ℝ → ℝ) (a : ℝ) : Prop :=
  (R a = 0 ∧ a = 0) ∨ ∃ (m : ℤ) (e : ℕ), 2^52 ≤ |m| ∧ |m| < 2^53 ∧
    R a = m * (2:ℝ)^e * q

theorem half_step (h : Rounds q R) {a d : ℝ} (hd : 0 < d)
    (left : Grid q (R a - d)) (right : Grid q (R a + d)) :
    2 * |R a - a| ≤ d := by
  have hl := h.near a _ left
  have hr := h.near a _ right
  rcases le_total a (R a) with ha | ha
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hl ⊢
    rcases le_total a (R a - d) with hh|hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hl
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hl
      linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at hr ⊢
    rcases le_total a (R a + d) with hh|hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hr
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hr
      linarith

theorem Rounds.bound (h : Rounds q R) {a : ℝ} (ha : Accepted q R a) :
    |R a - a| * 2^53 ≤ |R a| := by
  rcases ha with ⟨hz,rfl⟩ | ⟨m,e,lo,hi,he⟩
  · simp [hz]
  rw [abs_lt] at hi
  have hq := h.pos
  have hd : 0 < (2:ℝ)^e * q := by positivity
  have h₁ : Grid q (R a - 2^e*q) := by
    refine ⟨m-1,e,by rw [abs_le]; omega,?_⟩
    rw [he]
    push_cast
    ring
  have h₂ : Grid q (R a + 2^e*q) := by
    refine ⟨m+1,e,by rw [abs_le]; omega,?_⟩
    rw [he]
    push_cast
    ring
  calc
    _ = 2^52 * (2 * |R a - a|) := by ring
    _ ≤ 2^52 * ((2:ℝ)^e*q) := mul_le_mul_of_nonneg_left (half_step h hd h₁ h₂) (by positivity)
    _ ≤ |(m:ℝ)| * (2^e*q) := mul_le_mul_of_nonneg_right (by exact_mod_cast lo) hd.le
    _ = _ := by rw [he,mul_assoc,abs_mul,abs_of_pos hd]

/-- On grid inputs, a reported zero in the last subtraction is exact
for those two inputs, even if they are already rounded products. -/
theorem final_zero (h : Rounds q R) {x y : ℝ} (hz : diff R x y = 0) :
    Accepted q R (R x - R y) := Or.inl ⟨hz,sub_eq_zero.mpr ((h.cancel x y).mp hz)⟩

theorem error (h : Rounds q R) {x y : ℝ}
    (hx : Accepted q R x) (hy : Accepted q R y) (hd : Accepted q R (R x - R y)) :
    |diff R x y - (x-y)| * 2^53 ≤ |R x| + |R y| + |diff R x y| := by
  have ha : |diff R x y - (x-y)| ≤ |R x-x| + |R y-y| + |diff R x y - (R x-R y)| := by
    calc
      _ = |((R x-x) - (R y-y)) + (diff R x y - (R x-R y))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  exact (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^53)).trans
    (by rw [add_mul,add_mul]; exact add_le_add (add_le_add (h.bound hx) (h.bound hy)) (h.bound hd))

def report (R : ℝ → ℝ) (v : Tri) : Mat := fun i j =>
  diff R ((v i).re * (v j).im) ((v j).re * (v i).im)

theorem orientation (h : Rounds q R) (v : Tri) (i j : Site) :
    (0 < report R v i j → 0 < A v i j) ∧ (report R v i j < 0 → A v i j < 0) ∧
    (report R v i j = 0 ↔ R ((v i).re * (v j).im) = R ((v j).re * (v i).im)) := by
  have hs := h.sign ((v i).re * (v j).im) ((v j).re * (v i).im)
  exact ⟨fun hp => sub_pos.mpr (hs.1 hp),fun hn => sub_neg.mpr (hs.2 hn),h.cancel _ _⟩

theorem area_error (h : Rounds q R) (v : Tri) (i j : Site)
    (hx : Accepted q R ((v i).re * (v j).im)) (hy : Accepted q R ((v j).re * (v i).im))
    (hd : Accepted q R (R ((v i).re * (v j).im) - R ((v j).re * (v i).im))) :
    |report R v i j - A v i j| * 2^53 ≤
      |R ((v i).re * (v j).im)| + |R ((v j).re * (v i).im)| + |report R v i j| :=
  error h hx hy hd

end TriOctagon.AxialGrid
