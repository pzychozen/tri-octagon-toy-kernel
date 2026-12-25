module

public import TriOctagon.Balance
public import TriOctagon.NormalDescent

/-! RD §§4–5. Keep the aligned cycle in the paper's orientation.
The h=0 continuation has no singular division by h. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Native Balance
open scoped Real

abbrev Site := ZMod 3
abbrev Vec := Wells 3
abbrev Tri := State 3

def rangeH := Set.Icc (0:ℝ) (1/4)
def centered (x : Vec) := ∑ i, x i = 0
def sigma (r : Vec) := ∑ i, r i
def aligned (x r : Vec) : Prop := ∀ i, 0 < r i ∧
  r i*(1+x i-r i^2) + (sigma r-3*r i)/6 = 0

def A (x : Vec) := (x 0-x 1)*(x 1-x 2)*(x 2-x 0)
def V (r : Vec) := (r 0-r 1)*(r 0-r 2)*(r 1-r 2)
def pair (r : Vec) (i j : Site) := r i + r j + sigma r/(6*r i*r j)
def Q (r : Vec) := pair r 0 1 * pair r 0 2 * pair r 1 2
def s₃ (r : Vec) := r 0*r 1*r 2
def Kh (h : ℝ) (r : Vec) :=
  h^2*sigma r ^ 3/360 + (h/90-h^2/180)*sigma r*(r 0*r 1+r 0*r 2+r 1*r 2) +
    (h/20-1/15)*s₃ r
def scale (h : ℝ) (r : Vec) := (1-3*h/10)*Kh h r/(60*s₃ r^2)
def normalized (h : ℝ) (r : Vec) := V r * scale h r
def SC (h : ℝ) (r : Vec) := -scale h r / Q r
def raw (h : ℝ) (r : Vec) := obstruction (h/6) (h/10) (r 0) (r 1) (r 2)

def aC (h : ℝ) := (1-3*h/10)*(8-18*h-3*h^2)/112500
def cD (h : ℝ) := √3*(33*h^2-240*h+688)/(6*(1-3*h)^3)

variable {x r : Vec}

theorem sigma_pos (ha : aligned x r) : 0 < sigma r :=
  Finset.sum_pos (fun i _ => (ha i).1) Finset.univ_nonempty

theorem pair_pos (ha : aligned x r) (i j : Site) : 0 < pair r i j := by
  have hi := (ha i).1
  have hj := (ha j).1
  have hs := sigma_pos ha
  unfold pair
  positivity

theorem Q_pos (ha : aligned x r) : 0 < Q r :=
  mul_pos (mul_pos (pair_pos ha _ _) (pair_pos ha _ _)) (pair_pos ha _ _)

theorem differences (ha : aligned x r) (i j : Site) :
    x i - x j = (r i - r j) * pair r i j := by
  have hi := (ha i).1
  have hj := (ha j).1
  unfold pair
  field_simp
  linear_combination 6*r j * (ha i).2 - 6*r i * (ha j).2

theorem equality_iff (ha : aligned x r) (i j : Site) :
    x i = x j ↔ r i = r j := by
  rw [← sub_eq_zero,differences ha, mul_eq_zero, or_iff_left (pair_pos ha i j).ne', sub_eq_zero]

theorem orientation (ha : aligned x r) : A x = -(V r * Q r) := by
  unfold A V Q
  rw [differences ha 0 1,differences ha 1 2,show x 2-x 0 = -(x 0-x 2) by ring,
    differences ha 0 2]
  ring

theorem response_factor (ha : aligned x r) (h : ℝ) :
    normalized h r = A x * SC h r := by
  rw [orientation ha,SC,normalized]
  have hn := (Q_pos ha).ne'
  field_simp

theorem specialized_K (r : Vec) (h : ℝ) :
    K (h/6) (h/10) (r 0) (r 1) (r 2) = h * Kh h r := by
  rw [K,Kh,sigma,NormalForms.sum3,s₃]
  ring

theorem raw_normalized (ha : aligned x r) (h : ℝ) :
    raw h r = h^3 * normalized h r := by
  rw [raw,factorization _ _ (ha 0).1 (ha 1).1 (ha 2).1,specialized_K,normalized,scale,V,s₃]
  rw [mul_pow,mul_pow]
  ring

theorem generator (ha : aligned x r) :
    normalized 0 r = -V r/(900*s₃ r) := by
  have h₃ : 0 < s₃ r := mul_pos (mul_pos (ha 0).1 (ha 1).1) (ha 2).1
  simp only [normalized,scale,Kh,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
    zero_mul,zero_div,sub_zero,zero_sub,zero_add]
  field_simp
  ring

theorem leading_response (h : ℝ) : SC h 1 = aC h := by
  simp [SC,scale,Q,pair,Kh,s₃,sigma,aC]
  ring

theorem lower_response {h : ℝ} (hh : h ∈ rangeH) :
    1961/72000000 ≤ aC h := by
  obtain ⟨hl,hu⟩ := hh
  have ha : 37/40 ≤ 1-3*h/10 := by linarith
  have hb : 53/16 ≤ 8-18*h-3*h^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 75/4+3*h by linarith)]
  unfold aC
  linarith [mul_le_mul ha hb (by norm_num) (by linarith)]

theorem lower_drift {h : ℝ} (hh : h ∈ rangeH) :
    314*√3/3 ≤ cD h := by
  obtain ⟨hl,hu⟩ := hh
  have ha : 0 < 1-3*h := by linarith
  have hb : (1-3*h)^3 ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have hc : 628 ≤ 33*h^2-240*h+688 := by nlinarith
  rw [cD,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 3),
    mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 3)]

theorem leading_zero :
    aC 0 = 2/28125 ∧ cD 0 = 344*√3/3 ∧ cD 0/aC 0 = 1612500*√3 := by
  unfold aC cD
  constructor
  · norm_num
  constructor <;> ring

theorem border {h : ℝ} (hh : h ∈ rangeH) :
    1/25600 ≤ |-(3*h-1)^2/1600| := by
  obtain ⟨_,hu⟩ := hh
  rw [abs_of_nonpos (by nlinarith [sq_nonneg (3*h-1)])]
  nlinarith

theorem zero_lines (x : Vec) :
    A x = 0 ↔ x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 0 := by
  simp [A,mul_eq_zero,sub_eq_zero,or_assoc]

end TriOctagon.ResponseDrift
