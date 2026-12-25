module

public import TriOctagon.ABCStageBounds
public import TriOctagon.ABCIdentity

/-! Joint propagation through the three sites. The positivity tests imply
that the actual radial and final gauge divisors are live in a neighbourhood. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet FlipArithmetic Filter Topology

theorem positive_near {z : V} {a : Jet} {f : V → ℝ}
    (h : Enc z a f) (e : live a = true) : ∀ᶠ y in 𝓝 z, 0 < f y := by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨v,df,_⟩ := h e.1
  exact df.continuousAt.eventually (lt_mem_nhds (positive_of v e.2))

theorem valid_rows {μ : Jet} {x : I → Jet} (h : valid μ x = true) (i : I) :
    (run μ x i).ok = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2 i

theorem guards_ok {μ : Jet} {x : I → Jet} (h : valid μ x = true) :
    (∀ i, live (guards μ x i).1 = true) ∧ live (guards μ x 0).2 = true := by
  simp only [valid,safe,Bool.and_eq_true] at h
  refine ⟨?_,h.1.2⟩
  intro i
  rcases (by decide : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2

set_option maxHeartbeats 350000
set_option maxRecDepth 8000

theorem verified_step {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u)
    {μ : Jet} {x : I → Jet} {z : V} {F : V → ℝ} {Y : V → V}
    (m : Enc z μ F) (s : ∀ i, Enc z (x i) (fun y => Y y i)) (h : valid μ x = true) :
    (∀ i, Enc z (run μ x i) (fun y => Eval.formula Real.sqrt tail (params u) (F y) (Y y) i)) ∧
      ∀ᶠ y in 𝓝 z, Identity.Safe Real.sqrt tail (params u) (F y) (Y y) := by
  have c := par_sound hu fx z
  have a := enc_div m (s 4)
  have w := fun i => s (StripGraph.coord i)
  have b := enc_b c (s 3)
  have r := enc_pr c a (W := fun y i => Y y (StripGraph.coord i)) w b
  have e := enc_pi c a (W := fun y i => Y y (StripGraph.coord i)) w b
  have p := enc_radii a r e
  have k := enc_phase c a (s 4) r e p
  have l := enc_outR a r e k
  have j := enc_outI a r e k
  have lr := enc_anchor c l
  have ji := enc_anchor c j
  have d := enc_den a lr ji
  refine ⟨enc_result c (W := fun y i => Y y (StripGraph.coord i)) w (s 3)
    (enc_qr a l j lr ji d) (enc_qi a l j lr ji d),?_⟩
  have g := guards_ok h
  dsimp only [guards] at g
  dsimp only [Identity.Safe]
  exact (eventually_all.mpr fun i => positive_near ((p i).full a) (g.1 i)).and
    (positive_near (d.full a) g.2)
end TriOctagon.ABC.Sweep
