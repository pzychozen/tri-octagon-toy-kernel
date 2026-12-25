module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Frozen curve and the twelve sampled angles, conditional on the positive
continuous sixfold contact profile of each half. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Central
open scoped Real

def wave (k x : ℝ) := Real.cos (3*(x-k))

theorem wave_flip (k x : ℝ) : wave k (x+π/3) = -wave k x := by
  unfold wave
  rw [show 3*(x+π/3-k) = 3*(x-k)+π by ring,Real.cos_add_pi]

theorem wave_repeat (k x : ℝ) : wave k (x+2*π/3) = wave k x := by
  rw [show x+2*π/3 = x+π/3+π/3 by ring,wave_flip,wave_flip,neg_neg]

/-- The minimum quotient and the exact range of the continuous amplitude test. -/
theorem frozen_threshold {T : ℝ → ℝ} {a h : ℝ} (ha : 0 < a)
    (hc : Continuous T) (hp : Function.Periodic T (π/3))
    (hb : ∀ x, a/2 < T x ∧ T x < h) (k : ℝ) :
    ∃ B : ℝ, a/2 < B ∧ B < h ∧
      IsLeast {b : ℝ | ∃ x, 0 < wave k x ∧ b = T x/wave k x} B ∧
      ∀ b : ℝ, 0 < b → ((∃ x, b*wave k x = T x) ↔ B ≤ b) := by
  let F := fun x => wave k x / T x
  have ht (x : ℝ) : 0 < T x := by linarith [(hb x).1]
  have hf : Continuous F :=
    Continuous.div (by unfold wave; fun_prop) hc (fun x => (ht x).ne')
  have hper : Function.Periodic F (2*π/3) := by
    intro x
    unfold F
    rw [wave_repeat,show x+2*π/3 = x+π/3+π/3 by ring,hp,hp]
  obtain ⟨u,_,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 0+2*π/3 by positivity)) hf.continuousOn
  have hmax (x : ℝ) : F x ≤ F u := by
    obtain ⟨v,hv,he⟩ := hper.exists_mem_Ico (by positivity) x 0
    rw [he]
    exact hm ⟨hv.1,hv.2.le⟩
  have hk : wave k k = 1 := by simp [wave]
  have hw : 0 < wave k u := by
    have he := hmax k
    unfold F at he
    rw [hk] at he
    have hv := (lt_div_iff₀ (ht u)).mp ((one_div_pos.mpr (ht k)).trans_le he)
    simpa using hv
  let B := T u/wave k u
  have hmin (x : ℝ) (hx : 0 < wave k x) : B ≤ T x/wave k x := by
    have hh := (div_le_div_iff₀ (ht x) (ht u)).mp (hmax x)
    exact (div_le_div_iff₀ hw hx).mpr (by linarith)
  have hpos : 0 < B := div_pos (ht u) hw
  have hbu : B*wave k u = T u := div_mul_cancel₀ _ hw.ne'
  have hbound : a/2 < B := (hb u).1.trans_le (hbu ▸
    mul_le_of_le_one_right hpos.le (show wave k u ≤ 1 from Real.cos_le_one _))
  have hhigh : B < h := by
    apply lt_of_le_of_lt (hmin k (by rw [hk]; norm_num))
    simpa [hk] using (hb k).2
  refine ⟨B,hbound,hhigh,⟨⟨u,hw,rfl⟩,?_⟩,fun b hbp => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hmin x hx
  constructor
  · rintro ⟨x,hx⟩
    have hp' := pos_of_mul_pos_right (show 0 < b*wave k x by rw [hx]; exact ht x) hbp.le
    exact (hmin x hp').trans_eq ((eq_div_iff hp'.ne').mpr hx).symm
  · intro hh
    let G := fun x => b*wave k x - T x
    have hg : Continuous G := by unfold G wave; fun_prop
    have hu : 0 ≤ G u := by unfold G; nlinarith
    have hv : G (u+π/3) ≤ 0 := by
      unfold G
      rw [wave_flip]
      nlinarith [ht (u+π/3)]
    obtain ⟨v,_,he⟩ := intermediate_value_Icc'
      (show u ≤ u+π/3 by linarith [Real.pi_pos]) hg.continuousOn ⟨hv,hu⟩
    exact ⟨v,sub_eq_zero.mp he⟩

def sample (T : Bool → ℝ → ℝ) (ψ b θ : ℝ) : Prop :=
  b*wave (61/250) θ = T true (ψ+θ) ∨
    -(b*wave (61/250) θ) = T false (ψ+θ+π)

theorem sample_repeat {T : Bool → ℝ → ℝ} (hp : ∀ σ, Function.Periodic (T σ) (π/3))
    (ψ b θ : ℝ) : sample T ψ b (θ+2*π/3) ↔ sample T ψ b θ := by
  have he (σ : Bool) (x : ℝ) : T σ (x+2*π/3) = T σ x := by
    rw [show x+2*π/3 = x+π/3+π/3 by ring,hp σ,hp σ]
  unfold sample
  rw [wave_repeat,← add_assoc,he,show ψ+θ+2*π/3+π = ψ+θ+π+2*π/3 by ring,he]

theorem first_four {T : Bool → ℝ → ℝ} (hp : ∀ σ, Function.Periodic (T σ) (π/3))
    (ψ b : ℝ) (m : ℕ) : sample T ψ b (m*π/6) → ∃ j : ℕ, j < 4 ∧ sample T ψ b (j*π/6) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hl : m < 4
    · exact ⟨m,hl,hm⟩
    apply ih (m-4) (by omega)
    apply (sample_repeat hp _ _ _).mp
    rw [Nat.cast_sub (show 4 ≤ m by omega),Nat.cast_ofNat,
      show ((m:ℝ)-4)*π/6 + 2*π/3 = m*π/6 by ring]
    exact hm

theorem sample_pair {T : Bool → ℝ → ℝ} (hp : ∀ σ, Function.Periodic (T σ) (π/3))
    (ht : ∀ σ x, 0 < T σ x) {b θ : ℝ} (hb : 0 < b)
    (hw : 0 < wave (61/250) θ) (ψ : ℝ) :
    (sample T ψ b θ ∨ sample T ψ b (θ+π/3)) ↔
      ∃ σ, b = T σ (ψ+θ) / wave (61/250) θ := by
  have he (σ : Bool) (x : ℝ) : T σ (x+π) = T σ x := by
    rw [show x+π=x+π/3+π/3+π/3 by ring,hp σ,hp σ,hp σ]
  have hn (σ : Bool) : -(b*wave (61/250) θ) ≠ T σ (ψ+θ) :=
    ne_of_lt ((neg_neg_of_pos (mul_pos hb hw)).trans (ht _ _))
  unfold sample
  rw [wave_flip,he,he,← add_assoc,hp true,hp false,mul_neg,neg_neg]
  simp only [hn,or_false,false_or,eq_div_iff hw.ne',Bool.exists_bool]
  tauto

theorem clock_contacts {T : Bool → ℝ → ℝ} (hp : ∀ σ, Function.Periodic (T σ) (π/3))
    (ht : ∀ σ x, 0 < T σ x) {b : ℝ} (hb : 0 < b) (ψ : ℝ) :
    (∃ j : Fin 12, sample T ψ b (j.val*π/6)) ↔
      ∃ σ, b = T σ ψ / Real.cos (732/1000) ∨
        b = T σ (ψ+π/6) / Real.sin (732/1000) := by
  have h1 : wave (61/250) 0 = Real.cos (732/1000) := by
    rw [wave,show 3*(0-61/250:ℝ) = -(732/1000) by ring,Real.cos_neg]
  have h2 : wave (61/250) (π/6) = Real.sin (732/1000) := by
    rw [wave,show 3*(π/6-61/250) = π/2-732/1000 by ring,Real.cos_pi_div_two_sub]
  have h3 : 0 < wave (61/250) 0 := by
    rw [h1]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
  have h4 : 0 < wave (61/250) (π/6) := by
    rw [h2]
    exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hs := sample_pair hp ht hb h3 ψ
  have hc := sample_pair hp ht hb h4 ψ
  rw [zero_add,add_zero,h1] at hs
  rw [h2] at hc
  rw [exists_or,← hs,← hc]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,hj'⟩ := first_four hp ψ b i.val hi
    have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hh with rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl (by simpa using hj'))
    · exact Or.inr (Or.inl (by simpa using hj'))
    · exact Or.inl (Or.inr (by convert hj' using 1; norm_num; ring))
    · exact Or.inr (Or.inr (by convert hj' using 1; norm_num; ring))
  · rintro ((h|h)|(h|h))
    · exact ⟨0,by simpa using h⟩
    · exact ⟨2,by convert h using 1; norm_num; ring⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨3,by convert h using 1; norm_num; ring⟩

end TriOctagon.Central
