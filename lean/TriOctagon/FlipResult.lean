module

public import TriOctagon.FlipJet

/-! Real consequences of the M2 interval evaluation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FlipJet
open FlipArithmetic Filter Topology

theorem coefficient_real {x : U} (h : Host x) :
    (0.2353870304413 < val x direct ∧ val x direct < 0.2353870304414) ∧
    (-0.1488621807197 < val x slaved ∧ val x slaved < -0.1488621807196) ∧
    (0.0865248497217 < val x c ∧ val x c < 0.0865248497219) := by
  obtain ⟨hd,hs,hc⟩ := coefficient
  have h₁ := bound h hd
  have h₂ := bound h hs
  have h₃ := bound h hc
  norm_num at h₁ h₂ h₃ ⊢
  exact ⟨h₁,h₂,h₃⟩

theorem signals {x : U} (h : Host x) :
    0 < val x wx ∧ 0 < val x wy ∧ val x gamma < 0 := by
  obtain ⟨ha,hb,hc⟩ := readouts
  exact ⟨lt_trans (by norm_num) (bound h ha).1,lt_trans (by norm_num) (bound h hb).1,
    lt_trans (bound h hc).2 (by norm_num)⟩

theorem order {x : U} (h : Host x) :
    0 < val x m₂ ∧ val x m₂ < val x m₁ ∧ val x m₁ < 1 := by
  have ha := bound h spectrum.1
  have hb := bound h spectrum.2.1
  exact ⟨lt_trans (by norm_num) hb.1,hb.2.trans ((by norm_num : _ < _).trans ha.1),
    ha.2.trans (by norm_num)⟩

theorem crossing {x : U} (h : Host x) (μ : ℝ) :
    (1-9*(val x critical+μ))*val x m₁ = -(1+9*val x m₁*μ) ∧
    (1-9*val x critical)*val x m₂ = -val x m₂ / val x m₁ ∧
    -val x m₂ / val x m₁ ∈ Set.Ioo (-1) 0 := by
  rw [critical,val_div,val_add,val_div,val_one,val_nat]
  simpa using Flip.crossing (order h).1 (order h).2.1 μ

def sumR (y : U) := y 0 + y 1 + y 2
def radialMap (x y : U) : U := fun i => (1-val x (d i))*y i + (1/5)*sumR y

theorem d_bounds {x : U} (h : Host x) (i : Site) :
    9/10 < val x (d i) ∧ val x (d i) < 1 := by
  have hh := bound h (radial.1 i)
  norm_num at hh
  exact hh

theorem g_val (x : U) : val x g = 1/5 := by norm_num [g,val]

theorem slave_total {x : U} (h : Host x) :
    sumR (fun i => val x (w i)) = val x total := by
  have hd : 0 < val x denom := lt_trans (by norm_num) (bound h radial.2).1
  have he : val x total * val x denom = val x (sum (fun i => B i / d i)) := by
    rw [total,val_div,div_mul_cancel₀ _ hd.ne']
  rw [denom] at he
  simp only [sumR,w,sum,val_add,val_sub,val_div,val_one,val_mul,g_val,
    div_eq_mul_inv] at he ⊢
  linear_combination -he

theorem slaving {x : U} (h : Host x) (i : Site) :
    val x (w i) - radialMap x (fun j => val x (w j)) i = val x (B i) := by
  have hd : 0 < val x (d i) := lt_trans (by norm_num) (d_bounds h i).1
  unfold radialMap
  rw [slave_total h]
  simp only [w,val_div,val_add,val_mul,g_val]
  field_simp
  ring

private theorem positiveDiag (a b c p q r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : 0 < p^2 + q^2 + r^2) : 0 < a*p^2 + b*q^2 + c*r^2 := by
  have hp := mul_nonneg ha.le (sq_nonneg p)
  have hq := mul_nonneg hb.le (sq_nonneg q)
  have hr := mul_nonneg hc.le (sq_nonneg r)
  by_cases p0 : p = 0
  · by_cases q0 : q = 0
    · simp only [p0,q0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        zero_add] at h
      linarith only [hp,hq,mul_pos hc h]
    · linarith only [hp,hr,mul_pos hb (sq_pos_of_ne_zero q0)]
  · linarith only [hq,hr,mul_pos ha (sq_pos_of_ne_zero p0)]

/-- Two strict form inequalities for the radial Jacobian. -/
theorem quadratic {x : U} (h : Host x) (y : U)
    (hy : 0 < y 0^2 + y 1^2 + y 2^2) :
    0 < BranchChart.dot y (radialMap x y) ∧
    BranchChart.dot y (radialMap x y) < (7/10)*(y 0^2+y 1^2+y 2^2) := by
  have lo (i : Site) := sub_pos.mpr (d_bounds h i).2
  have hi (i : Site) := sub_pos.mpr (d_bounds h i).1
  have hl := positiveDiag _ _ _ _ _ _ (lo 0) (lo 1) (lo 2) hy
  have hh := positiveDiag _ _ _ _ _ _ (hi 0) (hi 1) (hi 2) hy
  have hs : (sumR y)^2 ≤ 3*(y 0^2+y 1^2+y 2^2) := by
    unfold sumR
    nlinarith only [sq_nonneg (y 0-y 1),sq_nonneg (y 1-y 2),sq_nonneg (y 2-y 0)]
  have he : BranchChart.dot y (radialMap x y) =
      (1 - val x (d 0))*y 0^2 + (1 - val x (d 1))*y 1^2 +
      (1 - val x (d 2))*y 2^2 + (sumR y)^2 / 5 := by
    unfold BranchChart.dot radialMap sumR
    ring
  rw [he]
  exact ⟨by linarith only [hl,sq_nonneg (sumR y)],by linarith only [hs,hh]⟩

theorem radial_spectrum {x y : U} {ρ : ℝ} (h : Host x)
    (hy : 0 < y 0^2 + y 1^2 + y 2^2)
    (he : ∀ i, radialMap x y i = ρ*y i) : 0 < ρ ∧ ρ < 7/10 := by
  obtain ⟨ha,hb⟩ := quadratic h y hy
  unfold BranchChart.dot at ha hb
  simp only [he] at ha hb
  constructor
  · apply pos_of_mul_pos_left _ hy.le
    linarith only [ha]
  · apply (mul_lt_mul_iff_left₀ hy).mp
    linarith only [hb]

theorem reduced {x : U} (h : Host x) {f : ℝ → ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ᶠ μ : ℝ in 𝓝[>] 0, Flip.Normal (f μ) (val x c) (9*val x m₁*μ) (K*μ^2)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∃ a > 0, f μ a = -a ∧ f μ (-a) = a ∧
      |a^2 - 9*val x m₁*μ/val x c| ≤ K*μ^2/val x c ∧ ∃ ρ : ℝ,
      HasDerivAt (f μ ∘ f μ) ρ a ∧ 0 < ρ ∧ ρ < 1 ∧
      |ρ-(1-4*(9*val x m₁)*μ)| ≤ (8*K+9*(9*val x m₁)^2)*μ^2 ∧
      ∀ᶠ y in 𝓝 a, Tendsto (fun n : ℕ => (f μ ∘ f μ)^[n] y) atTop (𝓝 a) := by
  have hm := (order h).1.trans (order h).2.1
  have hc : 0 < val x c := lt_trans (by norm_num) (coefficient_real h).2.2.1
  exact Flip.small (mul_pos (by norm_num) hm) hc hk hf

end TriOctagon.FlipJet
