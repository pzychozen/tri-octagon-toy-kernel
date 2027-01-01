import Native309
import SRGFourMarks

/-! Conditional comparison. Neither the definition of the match nor the two
intensity statistics contains either target fraction. The two statistics
have different meanings and are compared by a proposed observation rule. -/
noncomputable section
namespace TriOctagon.Compare309
open SRGClosest SRGFourMarks SRGShared SRGHilbert Native309 Native Magnetic Readouts Alternating

def inner (k u v : ℕ) : ℝ := position (L k (1+v)) (L k (1+u))

def Fits (k u v : ℕ) (e g l : ℝ) (w : Wells 3) (x : Triad) (h : ℝ) : Prop :=
  areaMean x * inner k u v = response e g l w x h * outer k u v

variable {k u v : ℕ}

theorem input_match (e g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Fits k u v e g l w input h ↔ inner k u v = 24 * e^2 * outer k u v := by
  rw [Fits, entrance, all_edges _ _ _ _ _ _ (by rw [silent.2.2]; norm_num) hh]
  constructor <;> intro a <;> linarith only [a]

theorem selects (hk : 1 < k) (hc : Closest k u v) (lt : u < v)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Fits k u v (1/20) g l w input h ↔ k = 309 := by
  rw [input_match _ _ _ _ _ hh, ← inner_iff hk hc lt]
  change inner k u v = _ ↔ inner k u v / (12 * outer k u v) = _
  rw [div_eq_iff (by have := outer_pos hk u v; positivity)]
  constructor <;> intro a <;> linarith only [a]

theorem at_paper (hk : 1 < k) (hc : Closest k u v) (lt : u < v)
    (a : Wells 3) (m μ h : ℝ) (hh : h ≠ 0) :
    let p := paper a m μ
    Fits k u v p.ε p.g p.l p.k input h ↔ k = 309 :=
  selects hk hc lt _ _ _ _ hh

theorem four_marks (a : Wells 3) (m μ h : ℝ) (hh : h ≠ 0) :
    let p := paper a m μ
    let A := areaMean input
    let R := response p.ε p.g p.l p.k input h
    let t := Real.sqrt (firstSq 309 10 31 : ℝ)
    IsLeast {s : ℝ | Shared 309 s} t ∧ (fiber 309 t).ncard = 4 ∧
    (fun b : ℕ × ℕ => A * position b.1 b.2 / outer 309 10 31) '' fiber 309 t =
      {-A, A, -R, R} := by
  have x := paper_response a m μ input h (by rw [silent.2.2]; norm_num) hh
  dsimp only at x ⊢
  rw [x,entrance]
  have eq : (fun b : ℕ × ℕ => 1/12 * position b.1 b.2 / outer 309 10 31) =
      scaled 309 10 31 := by
    funext b
    unfold scaled
    ring
  rw [eq]
  exact witness

/-- Arbitrary tuning of the well coefficient destroys uniqueness across models. -/
theorem tune (hk : 1 < k) (lt : u < v) (g l : ℝ) (w : Wells 3)
    (h : ℝ) (hh : h ≠ 0) :
    ∃! e : ℝ, 0 < e ∧ Fits k u v e g l w input h := by
  have ho := outer_pos hk u v
  have hi : 0 < inner k u v := by
    have h1 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2 : (u:ℝ) < v := by exact_mod_cast lt
    have h3 := mul_pos h1 (sub_pos.mpr h2)
    unfold inner
    linarith only [h3,inner_formula k u v]
  let q := inner k u v / (24 * outer k u v)
  have hp : 0 < q := by unfold q; positivity
  have test (e : ℝ) : Fits k u v e g l w input h ↔ q = e^2 := by
    rw [input_match _ _ _ _ _ hh]
    unfold q
    rw [div_eq_iff (by positivity)]
    constructor <;> intro t <;> linarith only [t]
  refine ⟨Real.sqrt q, ⟨Real.sqrt_pos.mpr hp, (test _).mpr (Real.sq_sqrt hp.le).symm⟩, ?_⟩
  rintro e ⟨he,hm⟩
  apply (sq_eq_sq₀ he.le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp.le, (test _).mp hm]

theorem different_step (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Closest 41 6 7 ∧ Fits 41 6 7 (1/36) g l w input h := by
  constructor
  · refine ⟨rfl,?_⟩
    intro a b f
    by_contra! bad
    have t : (a+b)^2 ≤ 12^2 := Nat.pow_le_pow_left (by omega) _
    have h₁ : ((a:ℤ)+b)^2 ≤ 12^2 := by exact_mod_cast t
    have h₂ : (a:ℤ)*b = 42 := by exact_mod_cast f
    nlinarith only [h₁,h₂,sq_nonneg ((a:ℤ)-b)]
  · rw [input_match _ _ _ _ _ hh]
    norm_num [inner,outer,position,L]

end TriOctagon.Compare309
