module

public import TriOctagon.Neighbors
public import TriOctagon.Plateaus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Equal amplitudes and the smallest two mechanisms for splitting them

SRG Amplitude Equality §§2–5. All rows use incoming data. Enhancement
is outside the sine multiplier, and the common H factor acts on skipped
as well as active rows. Positions are used only to decide the incoming row.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Splitting
open Neighbors Plateaus
open scoped Real

def φ : ℝ := (1 + Real.sqrt 5)/2
def Ω : ℝ := 61/250
def lo := Ω/φ
def r : ℝ := 1/5
def sine (ω t : ℝ) := 1 + Real.sin (2*π*ω*t)/100
def weightAt (d ω ν : ℝ) := raw (matchWeight 3 ω ν) (1/10^8) d
def bump (x : ℝ) := Real.exp (-5*x^2)
def ratioTerms (x : ℝ) :=
  bump (x+2*Real.log φ) + bump (x+Real.log φ) +
  bump (x-Real.log φ) + bump (x-2*Real.log φ)
def indicator (d τ : ℝ) : ℝ := if |d-τ|/τ < 1/5 then 1 else 0
def towerTerm (ω ν τ : ℝ) : ℝ :=
  indicator (ω+ν) τ + if 1/100 < |ω-ν| then indicator |ω-ν| τ else 0

/-- Each list entry contributes even when two entries agree. -/
def enhancement (ω ν : ℝ) (tower : List ℝ) :=
  if 1/100 < |ω-ν| then
    (ratioTerms (Real.log (ω/ν)) + (tower.map (towerTerm ω ν)).sum/2)/1000
  else 0

@[simp] theorem same_frequency (ω : ℝ) (tower : List ℝ) :
    enhancement ω ω tower = 0 := by norm_num [enhancement]

variable {ι : Type} [Fintype ι]

/-- The type ι enumerates the selected neighbors. Its empty sum is zero. -/
def row (b ω t own : ℝ) (ν u R : ι → ℝ) (tower : List ℝ) : ℝ :=
  if (1:ℝ)/10^10 ≤ ∑ j, u j then
    active b (sine ω t) (15/100) own (mean u R)
      (∑ j, enhancement ω (ν j) tower * R j)
  else b*own

theorem active_equal (b ω t a : ℝ) (u : ι → ℝ) (tower : List ℝ)
    (hs : (1:ℝ)/10^10 ≤ ∑ j, u j) :
    row b ω t a (fun _ => ω) u (fun _ => a) tower = b*sine ω t*a := by
  have hp : (∑ j, u j) ≠ 0 := by linarith
  rw [row, ite_eq_left hs]
  simp [homogeneous u hp, active]
  ring

/-- The common compressor may include a common breathing bound. -/
theorem all_active {I : Type} (N : I → Type) [∀ i, Fintype (N i)]
    (b ω t a : ℝ) (w : ∀ i, N i → ℝ) (tower : List ℝ) (compress : ℝ → ℝ)
    (hs : ∀ i, (1:ℝ)/10^10 ≤ ∑ j, w i j) :
    ∀ i, compress (row b ω t a (fun _ => ω) (w i) (fun _ => a) tower) =
      compress (b*sine ω t*a) := by
  intro i
  rw [active_equal _ _ _ _ _ _ (hs i)]

def pairRow (b ω ν t own d : ℝ) (tower : List ℝ) :=
  row b ω t own (fun _ : Unit => ν) (fun _ => weightAt d ω ν) (fun _ => own) tower

theorem one_neighbor (b ω ν t own d : ℝ) (tower : List ℝ)
    (hs : (1:ℝ)/10^10 ≤ weightAt d ω ν) :
    pairRow b ω ν t own d tower = b*own*(sine ω t + enhancement ω ν tower) := by
  have hp : weightAt d ω ν ≠ 0 := by linarith
  have ht : (1:ℝ)/10^10 ≤ ∑ _ : Unit, weightAt d ω ν := by simpa using hs
  rw [pairRow, row, ite_eq_left ht]
  simp [active, mean, hp]
  field_simp
  ring

def heard (ρ : Option ℝ) (d : ℝ) : Prop := match ρ with
  | none => True
  | some radius => d < radius

def processed (ρ : Option ℝ) (ω d : ℝ) :=
  heard ρ d ∧ (1:ℝ)/10^10 ≤ weightAt d ω ω

/-- One candidate per row at N=2. A coincident tie has distance zero
for either candidate under a common frequency. -/
theorem two_agree (ρ : Option ℝ) (ω : ℝ) (x y : Position) :
    processed ρ ω (distance x y) ↔ processed ρ ω (distance y x) := by
  have h : distance x y = distance y x := by
    unfold distance
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]

theorem singleton_agrees (activeRow : Fin 1 → Prop) (i j : Fin 1) :
    activeRow i ↔ activeRow j := by rw [Subsingleton.elim i j]

theorem close_weight : weightAt (1/2) Ω Ω = 100000000 / 50000001 := by
  norm_num [weightAt, raw, matchWeight, Ω]

theorem close_active : (1:ℝ)/10^10 ≤ weightAt (1/2) Ω Ω := by
  rw [close_weight]
  norm_num

/-- Collinear positions 0, 1/2 and 3. The only eligible pair is the close one. -/
theorem three_positions :
    processed (some 1) Ω |0-1/2| ∧ processed (some 1) Ω |1/2-0| ∧
    ¬ heard (some 1) |3-0| ∧ ¬ heard (some 1) |3-1/2| ∧
    ¬ heard (some 1) |0-3| ∧ ¬ heard (some 1) |1/2-3| := by
  norm_num [processed, heard, close_active, close_weight]

theorem skipped (b ω t a : ℝ) (tower : List ℝ) :
    row b ω t a (fun _ : Empty => ω) (fun _ => 0) (fun _ => a) tower = b*a := by
  norm_num [row]

def allowedGain (b : ℝ) := 19/20 ≤ b ∧ b ≤ 21/20

theorem sine_bounds (ω t : ℝ) : 99/100 ≤ sine ω t ∧ sine ω t ≤ 101/100 := by
  unfold sine
  constructor <;> linarith only [Real.neg_one_le_sin (2*π*ω*t), Real.sin_le_one (2*π*ω*t)]

theorem interior {b a η : ℝ} (hb : allowedGain b)
    (ha : 99/100 ≤ a ∧ a ≤ 101/100) (hη : 0 ≤ η ∧ η ≤ 4/1000) :
    C (b*r*(a+η)) = b*r*(a+η) + ε := by
  obtain ⟨hb₁,hb₂⟩ := hb
  have h₁ : (19/20 : ℝ)*(99/100) ≤ b*(a+η) :=
    mul_le_mul hb₁ (by linarith) (by norm_num) (by linarith)
  have h₂ : b*(a+η) ≤ (21/20 : ℝ)*(101/100 + 4/1000) :=
    mul_le_mul hb₂ (by linarith) (by linarith) (by norm_num)
  apply unclipped <;> unfold r
  · unfold f
    linarith only [h₁,edges.1,eps_pos]
  · unfold h ε
    linarith only [h₂,edges.2]

theorem common_split {b : ℝ} (hb : allowedGain b) (tower : List ℝ) :
    let pair := C (pairRow b Ω Ω 1 r (1/2) tower)
    let isolated := C (b*r)
    pair - isolated = b*r/100 * Real.sin (61*π/125) ∧ 0 < pair - isolated := by
  have he := interior hb (sine_bounds Ω 1) (η:=0) (by norm_num)
  have hi := interior hb (a:=1) (by norm_num) (η:=0) (by norm_num)
  rw [add_zero] at he
  rw [add_zero, mul_one] at hi
  dsimp only
  rw [one_neighbor _ _ _ _ _ _ _ close_active, same_frequency, add_zero, he, hi]
  have eq : b*r*sine Ω 1 + ε - (b*r+ε) = b*r/100 * Real.sin (61*π/125) := by
    rw [sine, Ω, show 2*π*(61/250)*1 = 61*π/125 by ring]
    ring
  refine ⟨eq, ?_⟩
  rw [eq]
  have hp : 0 < b := by linarith only [hb.1]
  have hr : 0 < r := by norm_num [r]
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith only [Real.pi_pos]))

/-! ## Two different active bands, with both enhancement terms retained -/

theorem phi_bounds : 8/5 < φ ∧ φ < 5/3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold φ
  constructor <;> nlinarith

theorem lo_bounds : 3/5 * Ω < lo ∧ lo < 5/8 * Ω := by
  have hp : 0 < φ := by linarith only [phi_bounds.1]
  rw [lo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  unfold Ω
  constructor <;> linarith only [phi_bounds.1,phi_bounds.2]

theorem frequency_order : 0 < lo ∧ lo < Ω ∧ Ω < 1/4 := by
  have hs := lo_bounds
  unfold Ω at hs ⊢
  exact ⟨by linarith, by linarith, by norm_num⟩

theorem log_bounds : 0 < Real.log φ ∧ Real.log φ < 1 := by
  have hφ : 1 < φ := by linarith only [phi_bounds.1]
  refine ⟨Real.log_pos hφ, ?_⟩
  rw [← Real.exp_lt_exp, Real.exp_log (zero_lt_one.trans hφ)]
  linarith only [phi_bounds.2, Real.add_one_lt_exp one_ne_zero]

theorem ratio_logs : Real.log (Ω / lo) = Real.log φ ∧ Real.log (lo / Ω) = -Real.log φ := by
  have hΩ : 0 < Ω := by norm_num [Ω]
  have hp : 0 < φ := by linarith only [phi_bounds.1]
  have he : Ω / lo = φ := by unfold lo; field_simp
  have hf : lo / Ω = φ⁻¹ := by unfold lo; field_simp
  rw [he,hf,Real.log_inv]
  exact ⟨rfl,rfl⟩

theorem active_bands :
    (1:ℝ)/10^10 ≤ weightAt (1/2) lo Ω ∧ (1:ℝ)/10^10 ≤ weightAt (1/2) Ω lo := by
  have h0 : (1:ℝ)/2 ≤ Real.exp (-1/2) := by linarith only [Real.add_one_le_exp (-1/2)]
  have hp := pow_le_pow_left₀ (by norm_num) h0 6
  rw [← Real.exp_natCast_mul,show ((6:ℕ):ℝ)*(-1/2) = -3 by norm_num] at hp
  have he : Real.exp (-3) < Real.exp (-3 * Real.log φ ^ 2) := by
    rw [Real.exp_lt_exp]
    nlinarith only [log_bounds.1, log_bounds.2]
  unfold weightAt raw matchWeight
  rw [ratio_logs.1, ratio_logs.2, neg_sq]
  constructor <;> rw [le_div_iff₀ (by norm_num)] <;> linarith only [hp,he]

def tower := [lo,Ω]
def η := (1 + Real.exp (-5 * Real.log φ ^ 2) + Real.exp (-20 * Real.log φ ^ 2) +
  Real.exp (-45 * Real.log φ ^ 2))/1000

theorem enhancement_bounds : 0 < η ∧ η < 4/1000 := by
  have h (k : ℝ) (hk : k < 0) : Real.exp (k * Real.log φ ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hk (pow_pos log_bounds.1 _))
  unfold η
  refine ⟨by positivity, ?_⟩
  linarith only [h (-5) (by norm_num), h (-20) (by norm_num), h (-45) (by norm_num)]

theorem guard_open : 1/100 < Ω-lo := by
  have hh := lo_bounds.2
  unfold Ω at hh ⊢
  linarith only [hh]

theorem tower_tests :
    indicator (Ω+lo) lo = 0 ∧ indicator (Ω+lo) Ω = 0 ∧
    indicator (Ω-lo) lo = 0 ∧ indicator (Ω-lo) Ω = 0 := by
  obtain ⟨hl,hh⟩ := lo_bounds
  have hp := frequency_order.1
  have ho : 0 < Ω := by norm_num [Ω]
  unfold indicator
  simp only [div_lt_iff₀ hp, div_lt_iff₀ ho, abs_lt]
  refine ⟨ite_eq_right ?_,ite_eq_right ?_,ite_eq_right ?_,ite_eq_right ?_⟩ <;>
    intro h <;> linarith

private theorem ratio_hi : ratioTerms (Real.log φ) / 1000 = η := by
  unfold ratioTerms bump η
  rw [show -5 * (Real.log φ + 2*Real.log φ)^2 = -45*Real.log φ^2 by ring,
    show -5 * (Real.log φ + Real.log φ)^2 = -20*Real.log φ^2 by ring,
    show -5 * (Real.log φ - 2*Real.log φ)^2 = -5*Real.log φ^2 by ring,
    sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,Real.exp_zero]
  ring

private theorem ratio_neg (x : ℝ) : ratioTerms (-x) = ratioTerms x := by
  unfold ratioTerms bump
  rw [show (-x + 2*Real.log φ)^2 = (x-2*Real.log φ)^2 by ring,
    show (-x + Real.log φ)^2 = (x-Real.log φ)^2 by ring,
    show (-x - Real.log φ)^2 = (x+Real.log φ)^2 by ring,
    show (-x - 2*Real.log φ)^2 = (x+2*Real.log φ)^2 by ring]
  ring

theorem both_enhanced : enhancement lo Ω tower = η ∧ enhancement Ω lo tower = η := by
  obtain ⟨ha,hb,hc,hd⟩ := tower_tests
  have hp : 0 < Ω-lo := by linarith only [guard_open]
  simp only [enhancement, tower, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    towerTerm, abs_sub_comm lo Ω, abs_of_pos hp, guard_open, ite_eq_left, add_comm lo Ω,
    ha, hb, hc, hd, zero_div, add_zero, ratio_logs.1,ratio_logs.2,ratio_neg,ratio_hi]
  exact ⟨trivial,trivial⟩

theorem bands_split {b : ℝ} (hb : allowedGain b) :
    let high := C (pairRow b Ω lo 1 r (1/2) tower)
    let low := C (pairRow b lo Ω 1 r (1/2) tower)
    high - low = b*r/100 * (Real.sin (2*π*Ω) - Real.sin (2*π*lo)) ∧ 0 < high - low := by
  have hη := And.intro enhancement_bounds.1.le enhancement_bounds.2.le
  dsimp only
  rw [one_neighbor _ _ _ _ _ _ _ active_bands.2,one_neighbor _ _ _ _ _ _ _ active_bands.1,
    both_enhanced.1,both_enhanced.2,interior hb (sine_bounds Ω 1) hη,
    interior hb (sine_bounds lo 1) hη]
  have eq : b*r*(sine Ω 1 + η) + ε - (b*r*(sine lo 1 + η) + ε) =
      b*r/100 * (Real.sin (2*π*Ω) - Real.sin (2*π*lo)) := by
    simp only [sine,mul_one]
    ring
  refine ⟨eq, ?_⟩
  rw [eq]
  have hp : 0 < b := by linarith only [hb.1]
  have hr : 0 < r := by norm_num [r]
  obtain ⟨h0,h1,h2⟩ := frequency_order
  have hlow : 0 < 2*π*lo := by positivity
  have hlt := mul_lt_mul_of_pos_left h1 (show 0 < 2*π by positivity)
  have htop : 2*π*Ω < π/2 := by unfold Ω; linarith only [Real.pi_pos]
  apply mul_pos (by positivity)
  exact sub_pos.mpr (Real.strictMonoOn_sin
    ⟨by linarith, (hlt.trans htop).le⟩ ⟨by linarith, htop.le⟩ hlt)

/-! ## Specialization to the source clock t = 1 -/

def H (t : ℝ) := 2 * Real.exp (-t/2) * Real.cos t + Real.exp (-3*t/10) * Real.sin t +
  3/2 * Real.exp (-7*t/10) + Real.exp (-2*t/5)

def gain (normalizer : ℝ) := 1 + (H 1 / normalizer)/20

theorem H_zero : H 0 = 9/2 := by norm_num [H]

/-- Any sample maximum including zero, with a nonnegative added offset,
meets this hypothesis. We only need the envelope at t=1. -/
theorem source_gain {N : ℝ} (hn : |H 0| ≤ N) : allowedGain (gain N) := by
  rw [H_zero, abs_of_pos (by norm_num)] at hn
  have hp : 0 < N := by linarith
  have ha : Real.exp (-(1:ℝ)/2) ≤ 2/3 := by
    rw [neg_div, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (1/2)]
  have hb : Real.exp (-3*1/10) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hc : Real.exp (-7*1/10) ≤ 2/3 := by
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) ha
  have hd : Real.exp (-2*1/5) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he : |H 1| ≤ N := by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_cos_le_one 1)).1
      (show 0 ≤ 2 * Real.exp (-(1:ℝ)/2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one 1)
      (show 0 ≤ 2 * Real.exp (-(1:ℝ)/2) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin 1)
      (Real.exp_pos (-3*1/10)).le
    have h4 := mul_le_mul_of_nonneg_left (Real.sin_le_one 1)
      (Real.exp_pos (-3*1/10)).le
    unfold H
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hc,hd,h1,h2,h3,h4,hn,
      Real.exp_pos (-7*1/10), Real.exp_pos (-2*1/5)]
  have hr : |H 1 / N| ≤ 1 := by rw [abs_div, abs_of_pos hp, div_le_one hp]; exact he
  unfold allowedGain gain
  rw [abs_le] at hr
  constructor <;> linarith

theorem source_splits {N : ℝ} (hn : |H 0| ≤ N) :
    let b := gain N
    C (b*r) < C (pairRow b Ω Ω 1 r (1/2) [Ω]) ∧
    C (pairRow b lo Ω 1 r (1/2) tower) < C (pairRow b Ω lo 1 r (1/2) tower) :=
  ⟨sub_pos.mp (common_split (source_gain hn) [Ω]).2, sub_pos.mp (bands_split (source_gain hn)).2⟩

end TriOctagon.Splitting
