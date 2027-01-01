import CycleSign

/-! Straight interpolation between actual precisely selected vertices.
Identity of continuous labels here is different from the given signed readout reversal. -/
noncomputable section
namespace TriOctagon.CycleChord
open StripGraph Alternating
open Strip (V reflect)
open StripNewton (Parameters domain)
open Readouts (Triad mirror)
open Symmetry (rotate)
open VesicaOrigins (optimal equisided two_origins plus minus)
open CycleBoxes CycleSign

def line (x y : Triad) (s : ℝ) : Triad := fun j => ((1-s:ℝ):ℂ)*x j + (s:ℂ)*y j
def back (t : ℝ) := 1 - |1-t|
def chord (x y : Triad) (t : ℝ) : Triad := line x y (back t)

theorem endpoints (x y : Triad) :
    chord x y 0 = x ∧ chord x y 1 = y ∧ chord x y 2 = x := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> norm_num [chord,line,back]

theorem retraces (x y : Triad) (t : ℝ) : chord x y (2-t) = chord x y t := by
  unfold chord back
  rw [show 1-(2-t) = -(1-t) by ring,abs_neg]

theorem line_cont (x y : Triad) : Continuous (line x y) := by
  unfold line
  exact continuous_pi (fun _ => by fun_prop)

theorem line_clear {x y : Triad} (hx : Clear x) (hy : Clear y)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : Clear (line x y s) := by
  have a := sub_nonneg.mpr hs.2
  have b := hs.1
  have h (u v : ℝ) (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10) :
      |(1-s)*u+s*v| ≤ 1/10 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    obtain ⟨h₃,h₄⟩ := abs_le.mp hv
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁ a,mul_le_mul_of_nonneg_left h₃ b]
    · linarith only [mul_le_mul_of_nonneg_left h₂ a,mul_le_mul_of_nonneg_left h₄ b]
  simp only [Clear,line,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  refine ⟨?_,?_,?_⟩
  · convert h _ _ hx.1 hy.1 using 2
    ring
  · convert h _ _ hx.2.1 hy.2.1 using 2
    ring
  · linarith only [mul_le_mul_of_nonneg_left hx.2.2 a,mul_le_mul_of_nonneg_left hy.2.2 b]

def NoSwap (w : ℝ → Triad) : Prop :=
  ContinuousOn w (Set.Icc 0 2) ∧ w 2 = w 0 ∧ (∀ t ∈ Set.Icc (0:ℝ) 2, Narrow (w t)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 2, plus (w t) ≠ minus (w t) ∧
      ∀ o, optimal (w t) o ↔ o = plus (w t) ∨ o = minus (w t)) ∧
    ∀ o, track w o → o 2 = o 0

theorem no_swap (w : ℝ → Triad) (hw : ContinuousOn w (Set.Icc 0 2))
    (he : w 2 = w 0) (hn : ∀ t ∈ Set.Icc (0:ℝ) 2, Narrow (w t)) : NoSwap w :=
  ⟨hw,he,hn,fun t ht => two_origins _ (distinct (hn t ht)),returns w hw hn he⟩

theorem line_rotate (x y : Triad) (b : ℂ) (s : ℝ) :
    line (rotate b x) (rotate b y) s = rotate b (line x y s) := by
  funext i
  unfold line rotate
  ring

theorem closed {x y : Triad} (hx : Clear x) (hy : Clear y) {b : ℂ} (hb : ‖b‖ = 1) :
    NoSwap (chord (rotate b x) (rotate b y)) := by
  apply no_swap
  · exact ((line_cont _ _).comp (show Continuous back by unfold back; fun_prop)).continuousOn
  · simpa using retraces (rotate b x) (rotate b y) 0
  · intro t ht
    unfold chord
    rw [line_rotate]
    apply rotated _ hb
    apply clear_narrow
    apply line_clear hx hy
    unfold back
    exact ⟨sub_nonneg.mpr (abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])),
      sub_le_self _ (abs_nonneg _)⟩

variable {p : Model} {z : V}

theorem selected (hp : Parameters p) (hz : z ∈ domain) (he : BranchChart.q p z = reflect z) :
    let x := input p z
    quotient p x = mirror x ∧ quotient p (quotient p x) = x ∧
    F p x = rotate (phase p (F p x)) (mirror x) ∧
    NoSwap (chord x (quotient p x)) ∧
    ∀ c : ℂ, ‖c‖ = 1 →
      F p (rotate c x) = rotate c (F p x) ∧
      F p (F p (rotate c x)) = rotate c x ∧
      F p (rotate c x) ≠ rotate c x ∧
      NoSwap (chord (rotate c x) (F p (rotate c x))) := by
  have h := StripCase.cycle hp hz he
  have hx := initial hp hz
  refine ⟨h.eqn,h.quotient_cycle.1,h.lift,?_,?_⟩
  · rw [h.eqn]
    have one (w : Triad) : rotate 1 w = w := by funext i; simp [rotate]
    simpa only [one] using closed hx (reflected hx) (b:=1) (by norm_num)
  · intro c hc
    refine ⟨F_rotate h.live hc,(h.neutral hc).1,(h.neutral hc).2,?_⟩
    rw [F_rotate h.live hc]
    exact closed hx (moved hp hz) hc

/- A uniquely cheaper assignment on the way out stays cheaper when reversed.
The identity case and transposition case are both involutions. -/
def cost (a b c d : ℂ) : ℝ := ‖a-c‖^2 + ‖b-d‖^2
theorem assignment (a b c d : ℂ) :
    cost a b c d - cost a b d c = cost c d a b - cost c d b a := by
  unfold cost
  rw [norm_sub_rev c a,norm_sub_rev d b,norm_sub_rev c b,norm_sub_rev d a,add_comm (‖b - c‖^2)]

#print axioms selected
end TriOctagon.CycleChord
