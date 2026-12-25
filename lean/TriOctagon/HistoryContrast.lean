module

public import TriOctagon.HistoryRay

/-! The entire raw coherence history fails to determine the EMA observer,
even with the onset value m = 0 known and the coefficient profile fixed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.HistoryChart
open Historical Symmetry HistoryRows Lens

def plus (r : Levels) := rotate Complex.I (lift r)
def minus (r : Levels) := rotate (-Complex.I) (lift r)
def mem (a : Profile) (x : Tri) (n : ℕ) := history a x n .ema

theorem same_series (a : Profile) {r : Levels} (h : box r) (n : ℕ) :
    let x := raw a (plus r) n
    let y := raw a (minus r) n
    Coherence.raw x = Coherence.raw y ∧
    (chart x,Readouts.intensity x) = (chart y,Readouts.intensity y) := by
  suffices he : Coherence.raw (raw a (plus r) n) = Coherence.raw (raw a (minus r) n) from
    ⟨he,of_raw he⟩
  have hp := Complex.norm_I
  have hm : ‖-Complex.I‖ = 1 := by simp
  rw [plus,minus,orbit a h n hp,orbit a h n hm,Coherence.raw_rotate _ hp,
    Coherence.raw_rotate _ hm]

theorem impulses {r : Levels} (h : box r) :
    1/9 ≤ innovation (plus r) ∧ innovation (minus r) = -innovation (plus r) := by
  have hv : cubic (plus r) = r 0*r 1*r 2 := by
    simp [cubic,plus,rotate,lift]
  have hw : cubic (minus r) = -(r 0*r 1*r 2) := by
    simp [cubic,minus,rotate,lift]
  have hb : 1/8 ≤ r 0*r 1*r 2 := by
    have hn (i) : 0 ≤ r i := by linarith [(h i).1]
    rw [show (1:ℝ)/8 = 1/2 * (1/2) * (1/2) by norm_num]
    exact mul_le_mul (mul_le_mul (h 0).1 (h 1).1 (by norm_num) (hn 0))
      (h 2).1 (by norm_num) (mul_nonneg (hn 0) (hn 1))
  have hp : 0 ≤ r 0*r 1*r 2 := by linarith
  simp only [innovation,hv,hw,abs_neg,abs_of_nonneg hp,neg_div]
  exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),trivial⟩

theorem opposite (a : Profile) {r : Levels} (h : box r) (n : ℕ) :
    mem a (minus r) n = -mem a (plus r) n ∧
    (1-(99/100)^n)/9 ≤ mem a (plus r) n := by
  induction n with
  | zero => norm_num [mem,history,memory]
  | succ n ih =>
    have kp : raw a (plus r) (n+1) = plus (levels a r (n+1)) :=
      orbit a h _ Complex.norm_I
    have km : raw a (minus r) (n+1) = minus (levels a r (n+1)) :=
      orbit a h _ (by simp : ‖-Complex.I‖ = 1)
    obtain ⟨hb,hs⟩ := impulses (remains a h (n+1))
    unfold mem at *
    rw [read_new,read_new a (plus r) (n:=n),km,kp,pow_succ]
    simp only [remember,advance,hs,ih.1]
    constructor
    · ring
    · linarith [ih.2]

theorem no_decoder (a : Profile) {n : ℕ} (hn : 0 < n) :
    ¬ ∃ f : (ℕ → Site → Site → ℂ) → ℝ, ∀ x : Tri,
      f (fun j => Coherence.raw (raw a x j)) = mem a x n := by
  rintro ⟨f,hf⟩
  let r : Levels := fun _ => 1
  have h : box r := by intro; norm_num [r]
  have eq := congrArg f (funext (fun j => (same_series a h j).1))
  rw [hf,hf] at eq
  obtain ⟨hs,hb⟩ := opposite a h n
  have hp := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num) hn.ne'
  linarith

end TriOctagon.HistoryChart
