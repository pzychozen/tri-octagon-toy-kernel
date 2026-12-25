module

public import TriOctagon.AxialProgram

/-! Two product roundings and one rounded subtraction in AX01.
Use a positive minimum quantum q and 53 significant bits. The grid has
no upper exponent cutoff. Only successful, finite observations are in scope.
Deterministic ties of either kind are allowed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid

/-- The redundant endpoint ±2^53 just carries into the next binade. -/
def Grid (q x : ℝ) : Prop :=
  ∃ (m : ℤ) (e : ℕ), |m| ≤ 2^53 ∧ x = m * (2:ℝ)^e * q

structure Rounds (q : ℝ) (R : ℝ → ℝ) : Prop where
  pos : 0 < q
  onGrid : ∀ a, Grid q (R a)
  near : ∀ a b, Grid q b → |R a - a| ≤ |b - a|

variable {q : ℝ} {R : ℝ → ℝ}

theorem Rounds.fixed (h : Rounds q R) {x : ℝ} (hx : Grid q x) : R x = x := by
  have ha := h.near x x hx
  simpa [sub_eq_zero] using ha

theorem Rounds.zero (h : Rounds q R) : R 0 = 0 :=
  h.fixed ⟨0,0,by norm_num,by simp⟩

theorem Rounds.ordered (h : Rounds q R) : Monotone R := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! hf
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h.near a (R b) (h.onGrid b)) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (h.near b (R a) (h.onGrid a)) 2
  simp only [sq_abs] at h₁ h₂
  nlinarith only [h₁,h₂,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hf)]

theorem integral {x : ℝ} (h : Grid q x) : ∃ n : ℤ, x = n*q := by
  obtain ⟨m,e,_,rfl⟩ := h
  exact ⟨m*2^e,by push_cast; rfl⟩

theorem spacing (hq : 0 < q) {x y : ℝ} (a : Grid q x) (b : Grid q y) (hlt : x < y) :
    q ≤ y-x := by
  obtain ⟨n,rfl⟩ := integral a
  obtain ⟨m,rfl⟩ := integral b
  have h : n < m := by exact_mod_cast (lt_of_mul_lt_mul_right hlt hq.le)
  have hd : (1:ℝ) ≤ m - (n:ℝ) := by exact_mod_cast (show 1 ≤ m-n by omega)
  rw [← sub_mul]
  exact le_mul_of_one_le_left hq.le hd

/-- The rounded subtraction cannot hide a difference between grid points. -/
theorem Rounds.distinct (h : Rounds q R) {x y : ℝ} (a : Grid q x) (b : Grid q y) :
    R (x-y) = 0 ↔ x = y := by
  constructor
  · intro he
    rcases lt_trichotomy x y with lt|eq|gt
    · have l := spacing h.pos a b lt
      have t := h.ordered (show x-y ≤ -q by linarith)
      rw [he,h.fixed (show Grid q (-q) from ⟨-1,0,by norm_num,by simp⟩)] at t
      linarith [h.pos]
    · exact eq
    · have t := h.ordered (spacing h.pos b a gt)
      rw [he,h.fixed (show Grid q q from ⟨1,0,by norm_num,by simp⟩)] at t
      exact (h.pos.not_ge t).elim
  · rintro rfl
    rw [sub_self,h.zero]

def diff (R : ℝ → ℝ) (x y : ℝ) := R (R x - R y)

theorem Rounds.cancel (h : Rounds q R) (x y : ℝ) :
    diff R x y = 0 ↔ R x = R y := h.distinct (h.onGrid x) (h.onGrid y)

/-- Positive or negative reports have the exact sign. A zero may be inconclusive. -/
theorem Rounds.sign (h : Rounds q R) (x y : ℝ) :
    (0 < diff R x y → y < x) ∧ (diff R x y < 0 → x < y) := by
  have f := h.ordered
  unfold diff
  constructor
  · intro hp
    by_contra! hn
    exact hp.not_ge ((f (sub_nonpos.mpr (f hn))).trans_eq h.zero)
  · intro hn
    by_contra! hp
    exact hn.not_ge (h.zero.symm.trans_le (f (sub_nonneg.mpr (f hp))))

end TriOctagon.AxialGrid
