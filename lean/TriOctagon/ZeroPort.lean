module

public import TriOctagon.CarrierMean

/-! WT at κ = 0, including an inactive, nonempty receiver preparation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ZeroPort
open Shell

variable {Q V Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def force (κ : ℝ) (adj : V →L[ℝ] Q) (q : Q) (b : V) :=
  (-(κ^2)) • q + (Real.sqrt 2*κ) • adj b

def near (κ : ℝ) (J : Q →L[ℝ] V) (q : Q) (b : V) :=
  (Real.sqrt 2*κ) • J q - b

theorem decoupled (adj : V →L[ℝ] Q) (J : Q →L[ℝ] V) (q : Q) (b : V) :
    force 0 adj q b = 0 ∧ near 0 J q b = -b ∧
    (‖near 0 J q b‖^2-‖b‖^2)/2 = 0 := by
  simp [force,near]

theorem inherited (adj : V →L[ℝ] Q) (U : ℝ → Q → Q)
    (x : Q) (f b : ℝ → Q) (incoming : ℝ → V) (t : ℝ) :
    U t x + (∫ s in (0:ℝ)..t, U (t-s) (f s + force 0 adj (b s) (incoming s))) =
    U t x + (∫ s in (0:ℝ)..t, U (t-s) (f s)) := by
  simp [force]

theorem separate {rx tr rec : ℝ → ℝ} {a b : ℝ}
    (ht : rx b + tr b + rec b = rx a + tr a + rec a) (hr : rx b = rx a) :
    tr b + rec b = tr a + rec a := by linarith

def far (adj : Y →L[ℝ] V) (z : Y) (c : V) := Real.sqrt 2 • adj z - c

theorem stationary (C : V →L[ℝ] Y) (adj : Y →L[ℝ] V)
    {z : Y} (hz : adj z = 0) (hn : z ≠ 0) {β : ℝ} (hb : 0 < β) (t : ℝ) :
    far adj z 0 = 0 ∧
    β • deriv (fun _ : ℝ => z) t = Real.sqrt 2 • C 0 - C (adj z) ∧
    0 < β/2 * ‖z‖^2 := by
  simp [far,hz]
  positivity

theorem normal (n : Point) {S X : Type*} (tangent : S → Point) (g : S → X → ℝ)
    (h : X → ℝ) (horth : ∀ s, dot (tangent s) n = 0) (s : S) (x : X) :
    g s x • ((0:ℝ),dot (tangent s) (h x • n)) = 0 := by
  have h0 : dot (tangent s) (h x • n) = 0 := by
    have he := horth s
    simp [dot] at he ⊢
    linear_combination h x * he
  simp [h0]

/-- A free wave with zero initial data is also silent when its
boundary value vanishes on the preceding slab. -/
theorem transit {E : Type*} [Zero E] {θ t d T : ℝ} (hθ : d ≤ θ)
    (ht : t < T+d) {a : ℝ → E} (h : ∀ s, 0 ≤ s → s < T → a s = 0) :
    (if t < θ then (0:E) else a (t-θ)) = 0 := by
  split
  · rfl
  · exact h _ (by linarith) (by linarith)

end TriOctagon.ZeroPort
