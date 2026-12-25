module

public import TriOctagon.Accounting
public import TriOctagon.Lens
public import TriOctagon.Switch

/-! Identifiability of the feedback and launch dictionaries. These tests
are independent of a putative new carrier design. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bindings
open Stores Readouts

/-- An observer coincides with a frozen value for the whole interval
exactly when its incoming readings already equal that value. -/
theorem freeze (u : ℕ → ℝ) (m : ℝ) (N : ℕ) :
    (∀ n ≤ N, Lens.ema u m n = m) ↔ ∀ n < N, u n = m := by
  constructor
  · intro h n hn
    have h' := h (n+1) hn
    rw [Lens.ema,h n hn.le] at h'
    linarith
  · intro h n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Lens.ema,ih (by omega),h n hn]
      ring

/-- Removing exchange while retaining any passive observer cannot supply
the exposed successor when the neutral copy moves and the load was nontrivial. -/
theorem passive {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (read : E → A → E × A)
    (hread : ∀ q a, (read q a).1 = F q) {q : E} (hmove : F q ≠ q)
    {S s z L : ℝ} (off : residual 0 S (nextStore 1 s) z L = 0)
    (hload : s ≠ 1) (a : A) :
    (read q a).1 ≠ advance q (F q) z := by
  rw [hread]
  apply Ne.symm
  apply Accounting.uncoupled hmove
  rw [(Switch.doubling off).1]
  exact fun e => hload (by linarith)

/-- Absolute calibration cannot be recovered even if every line work
in a whole record is constrained by its mass and moment coefficients. -/
def Record (α κ S : ℝ) (h s η p q : ℕ → ℝ) : Prop :=
  h 0 = 1 ∧ ∀ n, h (n+1) = nextStore (h n) (s n) ∧
    residual (η n) S (h n) (s n) (α^2*p n + κ^2*q n) = 0

theorem rescale {α κ S c : ℝ} (hs : 0 < S) (hc : 0 < c)
    (h s η p q : ℕ → ℝ) :
    Record (c*α) (-(c*κ)) (c^2*S) h s η p q ↔ Record α κ S h s η p q := by
  have he (n : ℕ) :
      residual (η n) (c^2*S) (h n) (s n) ((c*α)^2*p n + (-(c*κ))^2*q n) =
      residual (η n) S (h n) (s n) (α^2*p n + κ^2*q n) := by
    unfold Stores.residual
    field_simp
  simp only [Record,he]

theorem no_energy_decoder {α κ S : ℝ} (hs : 0 < S) {h s η p q : ℕ → ℝ}
    (hr : Record α κ S h s η p q) :
    ¬ ∃ energy : (ℕ → ℝ) → (ℕ → ℝ) → ℝ, ∀ a b T, 0 < T →
      Record a b T h s η p q → energy h s = store T (h 0) := by
  rintro ⟨f,hf⟩
  have ha := hf _ _ _ hs hr
  have hb := hf _ _ _ (by positivity : 0 < 2^2*S)
    ((rescale hs (by norm_num : (0:ℝ)<2) h s η p q).mpr hr)
  rw [ha,hr.1] at hb
  unfold store at hb
  linarith

/-- A closed ledger can place the debit on either of two sufficiently
funded donors. Neither assignment changes the launch. -/
theorem donors {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0)
    {x y : ℝ} (hx : Loops.energy L (Loops.launch a) ≤ x)
    (hy : Loops.energy L (Loops.launch a) ≤ y) :
    let cost := Loops.energy L (Loops.launch a)
    ∃ p q : ℝ × ℝ, p ≠ q ∧
      (∀ r ∈ [p,q], 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 + cost = x+y) := by
  dsimp only
  have hp := (Loops.signed_cost hl ha).1
  refine ⟨(x-Loops.energy L (Loops.launch a),y), (x,y-Loops.energy L (Loops.launch a)), ?_, ?_⟩
  · intro e
    have := congrArg Prod.fst e
    dsimp at this
    linarith
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> dsimp <;> constructor <;> first | linarith | constructor <;> linarith

/-- One and the same passive record can be extended by different
receiving rules even after specifying the output intensity and planar W.
The example rules are witnesses of underdetermination only. -/
theorem receiver {D : Type} (data : D) (q : Triad) :
    ∃ f g : D → Triad → Triad,
      let a := f data q
      let b := g data q
      intensity a = intensity b ∧ wx a = wx b ∧ wy a = wy b ∧
      gamma a = -gamma b ∧ gamma a ≠ gamma b ∧ a ≠ b := by
  refine ⟨fun _ _ => hiddenExample, fun _ _ => mirror hiddenExample, ?_⟩
  dsimp only
  obtain ⟨hx,hy,_,hn⟩ := hidden_example
  obtain ⟨h₁,h₂,h₃⟩ := mirror_signed hiddenExample
  have hi := (mirror_squared hiddenExample).2.2.1
  have he : gamma hiddenExample ≠ gamma (mirror hiddenExample) := by
    rw [h₃]
    exact fun h => hn (by linarith)
  exact ⟨hi.symm, by rw [h₁,hx,neg_zero], by rw [h₂,hy,neg_zero],
    by rw [h₃,neg_neg], he, fun h => he (congrArg gamma h)⟩

end TriOctagon.Bindings
