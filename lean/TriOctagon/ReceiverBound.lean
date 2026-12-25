module

public import TriOctagon.Ports

/-!
# GM06 C16. Explicit sign margins at and beyond 100 widths

The input error consists of translation, centered kernel remainder, and
averaging over a finite receiving disk. The amplitude is signed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.ReceiverBound
open Loops

def weight (α : ℝ) := |(launch α).1| + |(launch α).2.1| + |(launch α).2.2|
def J := 57002 * Real.sqrt 3 / 85500
def Wy : ℝ := 57 / 400000

theorem weight_eq (α : ℝ) : weight α = J * (|α| * Wy) := by
  simp only [weight,J,Wy,launch,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_div,
    abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num
  ring

theorem weight_ratio : 0 < J ∧ J < 6/5 := by
  unfold J
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]⟩

theorem shape : 0 < Kc ∧ Kc < 1 ∧ 1/2 < radius ∧ radius < 1 := by
  have h₃ : (17:ℝ)/10 < Real.sqrt 3 ∧ Real.sqrt 3 < 18/10 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h₆ : (24:ℝ)/10 < Real.sqrt 6 ∧ Real.sqrt 6 < 25/10 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 6,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  have h₇ : (26:ℝ)/10 < Real.sqrt 7 ∧ Real.sqrt 7 < 27/10 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 7,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
  have hl : 74/100 < Kc := by unfold Kc; linarith
  have hu : Kc < 1 := by unfold Kc; linarith
  refine ⟨by linarith, hu, ?_, ?_⟩
  · rw [radius,lt_div_iff₀ (by positivity)]
    nlinarith [(mul_lt_mul_of_pos_right h₇.1 (show 0 < Kc by linarith))]
  · rw [radius,div_lt_iff₀ (by positivity)]
    nlinarith [(mul_lt_mul_of_pos_right h₇.2 (show 0 < Kc by linarith))]

def leading (g α a R : ℝ) := -(g*a^2*α*Wy)/(4*R^3)
def error (g α ℓ a R : ℝ) := g * weight α *
  (6*a^2*ℓ/(R-ℓ)^4 + 3*a^4/(2*(R-ℓ-a)^5) + 3*a^4/(2*(R-ℓ-2*a)^5))

def ratio (l p : ℝ) := 24*l/(1-l)^4 + 6*p^2/(1-l-p)^5 + 6*p^2/(1-l-2*p)^5

theorem normalize (g α ℓ a : ℝ) {R : ℝ} (hg : 0 < g) (hR : 0 < R) :
    error g α ℓ a R = |leading g α a R| * (J * ratio (ℓ/R) (a/R)) := by
  have hw : 0 < Wy := by norm_num [Wy]
  have h₁ : R-ℓ = R*(1-ℓ/R) := by field_simp
  have h₂ : R-ℓ-a = R*(1-ℓ/R-a/R) := by field_simp
  have h₃ : R-ℓ-2*a = R*(1-ℓ/R-2*(a/R)) := by field_simp
  rw [error,weight_eq,h₃,h₂,h₁,leading, abs_div,abs_neg,abs_mul,abs_mul,abs_mul,
    abs_of_pos hg,abs_of_nonneg (sq_nonneg a),abs_of_pos hw,
    abs_of_pos (by positivity : 0 < 4*R^3),ratio]
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem rational {l p : ℝ} (hl : l ∈ Set.Icc (0:ℝ) (1/100)) (hp : p ∈ Set.Icc (0:ℝ) (1/100)) :
    J * ratio l p ≤ 7804605427237675733225000/25890315358991719010197977 ∧
    J * ratio l p < 1/3 := by
  have h₁ : 24*l/(1-l)^4 ≤ 24*(1/100)/(1-1/100)^4 :=
    div_le_div₀ (by norm_num) (by linarith [hl.2]) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hl.2]) _)
  have h₂ : 6*p^2/(1-l-p)^5 ≤ 6*(1/100)^2/(1-2/100)^5 :=
    div_le_div₀ (by norm_num) (by linarith [pow_le_pow_left₀ hp.1 hp.2 2]) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hl.2,hp.2]) _)
  have h₃ : 6*p^2/(1-l-2*p)^5 ≤ 6*(1/100)^2/(1-3/100)^5 :=
    div_le_div₀ (by norm_num) (by linarith [pow_le_pow_left₀ hp.1 hp.2 2]) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hl.2,hp.2]) _)
  have he := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) weight_ratio.1.le
  have hb := he.trans (mul_le_mul_of_nonneg_right weight_ratio.2.le (by norm_num))
  unfold ratio
  exact ⟨hb.trans (by norm_num), hb.trans_lt (by norm_num)⟩

theorem positive {w : ℝ} (hw : 0 < w) :
    0 < w*Kc ∧ w*Kc < w ∧ w/2 < w*radius ∧ w*radius < w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shape
  exact ⟨by positivity,by nlinarith,by nlinarith,by nlinarith⟩

theorem budget {g α w R : ℝ} (hg : 0 < g) (hw : 0 < w) (ha : α ≠ 0)
    (hR : 100*w ≤ R) :
    error g α (w*Kc) (w*radius) R < |leading g α (w*radius) R| / 3 := by
  have hr : 0 < R := by linarith
  have h (x : ℝ) (hx : 0 < x) (hx' : x < w) : x/R ∈ Set.Icc (0:ℝ) (1/100) :=
    ⟨by positivity,(div_le_iff₀ hr).mpr (by linarith)⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := positive hw
  have hp : 0 < w*radius := by linarith
  have hn : leading g α (w*radius) R ≠ 0 := by
    unfold leading Wy
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by positivity) ha)
      (by norm_num))) (by positivity)
  rw [normalize g _ _ _ hg hr,div_eq_mul_one_div |leading g α (w*radius) R| 3]
  exact mul_lt_mul_of_pos_left (rational (h _ h₁ h₂) (h _ hp h₄)).2 (abs_pos.mpr hn)

theorem sign {g α w R S : ℝ} (hg : 0 < g) (hw : 0 < w) (ha : 0 < α)
    (hR : 100*w ≤ R)
    (h : |S - leading g α (w*radius) R| ≤ error g α (w*Kc) (w*radius) R) :
    S < -(2/3) * |leading g α (w*radius) R| ∧ 0 < -S := by
  have hr : 0 < R := by linarith
  have hp : 0 < w*radius := by linarith [(positive hw).2.2.1]
  have hn : leading g α (w*radius) R < 0 := by
    unfold leading Wy
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have he := (abs_lt.mp (h.trans_lt (budget hg hw ha.ne' hR))).2
  rw [abs_of_neg hn] at he ⊢
  constructor <;> linarith

end TriOctagon.ReceiverBound
