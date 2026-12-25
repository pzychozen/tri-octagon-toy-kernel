module

public import TriOctagon.LoopWork
public import TriOctagon.Forces
public import TriOctagon.MassShell

/-! Consequences and limitations of the declared calibration and storage laws.
None of these implications chooses a new update or a physical coupling. -/
@[expose] public section
namespace TriOctagon.Accounting
open Stores Forces

-- GM01. The positive product q and conversion constants fix the mass.
-- For fixed K,c every positive requested mass has its own positive q.
theorem product_for_mass {K c M : ℝ} (hk : 0 < K) (hc : 0 < c) (hm : 0 < M) :
    ∃! q : ℝ, 0 < q ∧ MassShell.mass q K c = M := by
  let q := (M*c^2/K)^2
  have hq : 0 < q := by unfold q; positivity
  have h : MassShell.mass q K c = M := by
    rw [MassShell.mass,Real.sqrt_sq (by positivity : 0 ≤ M*c^2/K)]
    field_simp
  refine ⟨q,⟨hq,h⟩,?_⟩
  rintro p ⟨hp,he⟩
  have hu := MassShell.mass_identity hq hc K
  have hv := MassShell.mass_identity hp hc K
  rw [he] at hv
  rw [h] at hu
  exact mul_left_cancel₀ (pow_ne_zero 2 hk.ne') (hv.symm.trans hu)

-- Different intensity calibrations can agree with the same collinear shell law.
theorem calibration {K c I : ℝ} (hk : 0 < K) (hc : 0 < c) (hi : 0 < I) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p ≠ q ∧
      MassShell.mass p K c = I ∧ MassShell.mass q K c = 2*I := by
  obtain ⟨p,⟨hp,he⟩,_⟩ := product_for_mass hk hc hi
  obtain ⟨q,⟨hq,hf⟩,_⟩ := product_for_mass hk hc (show 0 < 2*I by positivity)
  exact ⟨p,q,hp,hq,fun e => by rw [e] at he; linarith,he,hf⟩

-- A local virtual displacement, with an independent rotation of the frozen dipole.
-- G supplies the differential of the field at this position.
theorem virtual_work (m : ℝ) {Φ : ℝ → ℝ} {B a : ℝ → V} {t : ℝ}
    {v ω grad : V} {G : V →ₗ[ℝ] V}
    (hφ : HasDerivAt Φ (dot grad v) t) (hB : HasDerivAt B (G v) t)
    (ha : HasDerivAt a (cross ω (a t)) t) :
    HasDerivAt (fun s => m*Φ s - dot (a s) (B s))
      (m*dot grad v - dot (a t) (G v) - dot (cross (a t) (B t)) ω) t := by
  convert (hφ.const_mul m).sub (dot_rate ha hB) using 1
  simp [dot,cross]
  ring

theorem match_mass {passive inertia : ℝ} {g acc : V} (hg : g ≠ 0) (hi : 0 < inertia)
    (hlaw : inertia • acc = (-passive) • g) :
    acc = -g ↔ passive = inertia := by
  constructor
  · intro h
    rw [h,smul_neg,← neg_smul] at hlaw
    have hr : (-inertia + passive) • g = 0 := by
      rw [add_smul,hlaw,neg_smul,neg_add_cancel]
    have := (smul_eq_zero.mp hr).resolve_right hg
    linarith
  · intro h
    rw [h,neg_smul,← smul_neg] at hlaw
    exact (smul_right_injective V hi.ne') hlaw

-- GM03. On the full real store domain, the signed multiplier cannot be
-- reconstructed from its energy, even when the current native state is known.
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gains {x y : E} (h : y ≠ x) : Function.Injective (advance x y) := by
  intro s t he
  have hd : (s-t) • (y-x) = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr h))

theorem store_ambiguity {x y : E} (hy : y ≠ x) (S L : ℝ) :
    store S 1 = store S (-1) ∧
    residual 0 S 1 1 L = 0 ∧ residual 0 S (-1) (-1) L = 0 ∧
    ¬ ∃ predict : E → ℝ → E, ∀ h : ℝ, predict x (store S h) = advance x y h := by
  have hs : store S 1 = store S (-1) := by simp [store]
  refine ⟨hs,(nonneutral _ _ _ _).mpr rfl,(nonneutral _ _ _ _).mpr rfl,?_⟩
  rintro ⟨f,h⟩
  have hh := h 1
  rw [hs,h] at hh
  have := gains hy hh
  norm_num at this

theorem uncoupled {x y : E} (hy : y ≠ x) {h : ℝ} (hh : h ≠ 1) :
    advance x y h ≠ y := by
  intro he
  apply hh
  apply gains hy
  simpa [advance] using he

-- GM05. A positive signed-launch cost demands the same decrease elsewhere
-- if a closed energy account is imposed. The sign of the launch is invisible
-- to any readout of that scalar cost alone.
theorem donor {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0) {before after : ℝ}
    (h : after + Loops.energy L (Loops.launch a) = before) :
    after < before ∧ before-after = 270750001/40000000000000000*L*a^2 := by
  have hp := (Loops.signed_cost hl ha).1
  exact ⟨by linarith,by linarith [(Loops.launch_cost a L).1]⟩

theorem blind {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0) :
    ¬ ∃ predict : ℝ → Shell.Point,
      predict (Loops.energy L (Loops.launch a)) = Loops.launch a ∧
      predict (Loops.energy L (-Loops.launch a)) = -Loops.launch a := by
  rintro ⟨f,h,k⟩
  rw [(Loops.launch_cost a L).2,h] at k
  have hh : Loops.launch a = 0 := by
    apply (smul_right_injective Shell.Point (show (2:ℝ) ≠ 0 by norm_num))
    change (2:ℝ) • Loops.launch a = (2:ℝ) • (0 : Shell.Point)
    rw [smul_zero,two_smul]
    exact add_eq_zero_iff_eq_neg.mpr k
  have := (Loops.signed_cost hl ha).1
  simp [hh,Loops.energy,Shell.dot] at this

end TriOctagon.Accounting
