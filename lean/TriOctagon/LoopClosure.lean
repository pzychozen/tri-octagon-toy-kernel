module
public import TriOctagon.LoopReserve
public import TriOctagon.NativeRim

/-! GM05 §5 applied directly to the two finite-area readings. These
one-way experiments distinguish launch signs without choosing a donor
or a rule acting on another independently prepared native triad. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LoopScope
open Readouts Loops NativeRim

variable {R w g a L : ℝ} {A : Frames}

def impulse (a : ℝ) (q : Triad) :=
  jump a 0 (W q) (W (Bearings.phaseStep q))

theorem polarities (hg : 0 < g) (hw : 0 < w) (ha : 0 < a) (hR : 100*w ≤ R)
    (hi : Integrals R (w*Kc) (w*radius) g a A) (hl : 0 < L) :
    let q := Magnetic.input
    let u := reading R (w*Kc) (w*radius) g a A
    let v := reading R (w*Kc) (w*radius) g (-a) A
    impulse a q = launch a ∧ impulse a (mirror q) = launch (-a) ∧
    energy L (impulse a q) = energy L (impulse a (mirror q)) ∧
    0 < energy L (impulse a q) ∧ u < 0 ∧ v = -u ∧ 0 < v := by
  intro q u v
  have hs := (NativeRim.signed hg hw ha hR hi).2
  have h : launch (-a) = -launch a := by simp [launch,neg_div]
  have h₁ : impulse a q = launch a := (fourier a).2
  have h₂ : impulse a (mirror q) = -launch a := Loops.conjugate a
  rw [h₁,h₂,h]
  exact ⟨rfl,rfl,(launch_cost a L).2.symm,(signed_cost hl ha.ne').1,
    hs.1,reversal _ _ _ _ _ _,hs.2⟩

/-- Even the full recipient trajectory cannot recover the signed sample
in this passive setup, independently of the recorder. -/
theorem no_rim_decoder (hg : 0 < g) (hw : 0 < w) (ha : 0 < a) (hR : 100*w ≤ R)
    (hi : Integrals R (w*Kc) (w*radius) g a A)
    {O : Type} (read : O → ℝ → Triad → O) (z : Triad) (o : O) :
    let u := reading R (w*Kc) (w*radius) g a A
    let v := reading R (w*Kc) (w*radius) g (-a) A
    ¬ ∃ D : (ℕ → Triad) → ℝ,
      D (fun n => (listen Bearings.phaseStep read (fun _ => u) z o n).1) = u ∧
      D (fun n => (listen Bearings.phaseStep read (fun _ => v) z o n).1) = v := by
  intro u v
  obtain ⟨hn,hp⟩ := (NativeRim.signed hg hw ha hR hi).2
  exact no_response _ read _ _ _ _ (hn.trans hp).ne


/-- The continuum of ledger splits for the source persists for either
receiver rule. No physical transfer between the accounts is assumed. -/
theorem independent_choices (hg : 0 < g) (hw : 0 < w) (ha : 0 < a)
    (hR : 100*w ≤ R) (hi : Integrals R (w*Kc) (w*radius) g a A) (hl : 0 < L)
    {x y : ℝ} (hx : energy L (launch a) ≤ x) (hy : energy L (launch a) ≤ y) :
    let q := Magnetic.input
    let u := reading R (w*Kc) (w*radius) g a A
    let v := reading R (w*Kc) (w*radius) g (-a) A
    let debit := remaining x y (energy L (launch a))
    Function.Injective debit ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, let r := debit t
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧
      r.1 + r.2 + energy L (impulse a q) = x+y ∧
      r.1 + r.2 + energy L (impulse a (mirror q)) = x+y) ∧
    ∃ G : ℝ → Triad → Triad, G 0 = Bearings.phaseStep ∧ G v = Bearings.phaseStep ∧
      (∀ s z, intensity (G s z) = intensity (Bearings.phaseStep z) ∧
          W (G s z) = W (Bearings.phaseStep z)) ∧
      gamma (G u q) = -gamma (G v q) ∧ gamma (G v q) ≠ 0 ∧
      ∀ c : ℂ, Complex.normSq c = 1 → G u q ≠ Symmetry.rotate c (G v q) := by
  intro q u v debit
  obtain ⟨h₁,_,he,_,_,hv,hp⟩ := polarities hg hw ha hR hi hl
  obtain ⟨hi',hfund⟩ := continuum hl ha.ne' hx hy
  refine ⟨hi',fun t ht => ?_,exampleStep,in_silence,?_,?_,?_⟩
  · rw [← he,h₁]
    obtain ⟨hxx,hyy,hcost⟩ := hfund t ht
    exact ⟨hxx,hyy,hcost,hcost⟩
  · funext z
    exact ite_eq_right (not_lt.mpr hp.le)
  · intro s z
    obtain ⟨hi'',hw',_⟩ := same_launch s z a 0
    exact ⟨hi'',hw'⟩
  · obtain ⟨_,_,_,_,_,_,h⟩ := sign_ambiguity hp hl ha.ne'
    have hu : -v = u := by change v = -u at hv; rw [hv,neg_neg]
    rw [← hu]
    exact h

end TriOctagon.LoopScope
