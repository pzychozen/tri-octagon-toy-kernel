module

public import TriOctagon.Accounting
public import TriOctagon.Readouts

/-! GM01. Compatibility of a fixed product with changing intensity, and
identifiability under the proposed static test-body response law. -/
@[expose] public section
noncomputable section
namespace TriOctagon.MassTest
open Readouts MassShell Stores

def product (K c m : ℝ) := (m*c^2/K)^2

theorem fits {K c m : ℝ} (hk : 0 < K) (hc : 0 < c) (hm : 0 < m) :
    0 < product K c m ∧ mass (product K c m) K c = m := by
  unfold product
  refine ⟨by positivity, ?_⟩
  rw [mass, Real.sqrt_sq (by positivity : 0 ≤ m*c^2/K)]
  field_simp

theorem rate (K c b a : ℝ) {I : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt I v t) :
    HasDerivAt (fun s => product K c (b+a*I s))
      (2*(b+a*I t)*(c^2/K)^2*a*v) t := by
  have hh := ((((h.const_mul a).const_add b).mul_const (c^2)).div_const K).pow 2
  unfold product
  convert hh using 1
  ring

def shellValue (K c : ℝ) (x : Four) := mass ((group x).1 * (group x).2) K c

theorem lift_fixed (K c s t u : ℝ) (x : Four) :
    shellValue K c (lift s t u x) = shellValue K c x := by
  unfold shellValue
  rw [action]
  dsimp only
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

def before := intensity (fun _ => 1)
def after (l : ℝ) := intensity (Native.step (1/10) (1/60) l npcWells (fun _ => 1))

theorem one_step (l b a : ℝ) :
    (b+a*after l) - (b+a*before) = a/50000000 := by
  have h : after l - before = 1/50000000 := intensity_drift l
  linear_combination a*h

theorem obstruction (K c l b : ℝ) {a : ℝ} (ha : 0 < a) (x : Four)
    (h : shellValue K c x = b+a*before) (s t u : ℝ) :
    shellValue K c (lift s t u x) < b+a*after l := by
  rw [lift_fixed,h]
  exact sub_pos.mp ((one_step l b a).symm ▸ (by positivity : 0 < a/50000000))

theorem recalibrate {K c b a : ℝ} (hk : 0 < K) (hc : 0 < c)
    (hb : 0 ≤ b) (ha : 0 < a) (l : ℝ) :
    ∃ q r : ℝ, 0 < q ∧ q < r ∧ mass q K c = b+a*before ∧ mass r K c = b+a*after l := by
  have hp : 0 < before := by norm_num [before,intensity]
  have hm : 0 < b+a*before := by positivity
  have hg : b+a*before < b+a*after l := by linarith [one_step l b a]
  obtain ⟨hq,he⟩ := fits hk hc hm
  obtain ⟨_,hf⟩ := fits hk hc (hm.trans hg)
  refine ⟨_,_,hq,?_,he,hf⟩
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right hg (by positivity : 0 < c^2)) hk) (by positivity) (by decide)

-- External gradient and non-gravitational force held fixed during this comparison.
def acceleration (m : ℝ) (g f : V) := -g + m⁻¹ • f

theorem response {m : ℝ} (hm : 0 < m) (g f x : V) :
    m • x = (-m) • g + f ↔ x = acceleration m g f := by
  have he : m • acceleration m g f = (-m) • g + f := by
    rw [acceleration, smul_add, smul_neg, neg_smul, smul_inv_smul₀ hm.ne']
  rw [← he]
  exact ⟨fun h => by simpa [hm.ne'] using congrArg (fun y : V => m⁻¹ • y) h, fun e => by rw [e]⟩

theorem ambiguity {m n : ℝ} (g f : V) :
    acceleration m g f = acceleration n g f ↔ m = n ∨ f = 0 := by
  simp only [acceleration,add_right_inj]
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero, inv_inj]

theorem two_scales {K c I : ℝ} (hk : 0 < K) (hc : 0 < c) (hi : 0 < I) (g f : V) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p ≠ q ∧
      mass p K c = I ∧ mass q K c = 2*I ∧
      (acceleration (mass p K c) g f = acceleration (mass q K c) g f ↔ f = 0) := by
  obtain ⟨p,q,hp,hq,hne,h₁,h₂⟩ := Accounting.calibration hk hc hi
  refine ⟨p,q,hp,hq,hne,h₁,h₂,?_⟩
  rw [h₁,h₂,ambiguity,or_iff_right (by linarith : I ≠ 2*I)]

end TriOctagon.MassTest
