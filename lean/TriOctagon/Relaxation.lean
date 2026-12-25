module

public import TriOctagon.Residual
public import TriOctagon.Comparison
public import TriOctagon.NestedLimit

/-! TURN-03. One limiting point on the fixed circle for each admitted entrance. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Symmetry Filter Topology

theorem profile_fixed {r : Site → ℝ} (h : profile r) : aligned r = r := by
  have hr := h.2
  unfold realState at hr
  rw [stage_aligned] at hr
  funext i
  exact Complex.ofReal_injective (congrFun hr i)

theorem radial_limit {r : Site → ℝ} (h : profile r) {x : Tri} (hx : Admitted x) :
    Tendsto (fun n : ℕ => radial (phaseStep^[n] x)) atTop (𝓝 r) := by
  obtain ⟨t,ht⟩ := bearing_limit hx
  have hv := residual_limit (t := t) hx ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := (tendsto_zero_iff_norm_tendsto_zero.mp hv).const_mul (8 : ℝ)
  rw [mul_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun _ => norm_nonneg _) (fun n => comparison (y := radial (phaseStep^[n] x))
      (amplitude (stays hx n)) h.1 (profile_fixed h))

theorem limit_point {r : Site → ℝ} (h : profile r) {x : Tri} (hx : Admitted x) :
    ∃ t : ℝ, Tendsto (fun n : ℕ => phaseStep^[n] x) atTop
      (𝓝 (rotate (rotor t) (realState r))) := by
  obtain ⟨t,ht⟩ := bearing_limit hx
  refine ⟨t,tendsto_pi_nhds.mpr ?_⟩
  intro i
  have hr := (tendsto_pi_nhds.mp (radial_limit h hx) i).ofReal.mul_const (rotor t)
  have hl := (ht i).add hr
  simpa only [radial,sub_add_cancel,zero_add,rotate,realState,mul_comm (rotor t)] using hl

theorem relaxation :
    ∃! r : Site → ℝ, profile r ∧ r 0 < r 1 ∧ r 1 < r 2 ∧
      ∀ x : Tri, Admitted x → (∀ n : ℕ, Admitted (phaseStep^[n] x)) ∧
        ∃ t : ℝ, Tendsto (fun n : ℕ => phaseStep^[n] x) atTop
          (𝓝 (rotate (rotor t) (realState r))) := by
  obtain ⟨r,hr,hu⟩ := unique_profile
  have hp : profile r := hr
  have h01 : phaseWells 0 < phaseWells 1 := by norm_num [phaseWells]
  have h12 : phaseWells 1 < phaseWells 2 := by
    norm_num [phaseWells,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
  exact ⟨r,⟨hp,profile_order hp.1 (profile_fixed hp) h01,
    profile_order hp.1 (profile_fixed hp) h12,fun _ hx => ⟨stays hx,limit_point hp hx⟩⟩,
    fun _ h => hu _ h.1⟩

theorem no_nontrivial_return {x : Tri} (hx : Admitted x) {n : ℕ} (hn : 0 < n)
    {c : ℂ} (hc : ‖c‖ = 1) (he : phaseStep^[n] x = rotate c x) :
    phaseStep x = x ∧ c = 1 := by
  have hdec : Antitone (fun k : ℕ => potential (phaseStep^[k] x)) := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [Function.iterate_succ_apply']
    exact monotone_step (stays hx k)
  have hr : potential (rotate c x) = potential x := by
    have hd : intensities (rotate c x) = intensities x := by
      funext i
      simp [intensities,rotate,hc]
    have hg : edge (rotate c x) = edge x := by
      funext i j
      simp [edge,rotate,← mul_sub,hc]
    rw [potential,potential,hd,hg]
  have h1 : potential x ≤ potential (phaseStep x) := by
    simpa only [he,hr,Function.iterate_one] using hdec (show 1 ≤ n from hn)
  obtain ⟨hs,t,ht⟩ := fixed_shape hx ((equality hx).mp (le_antisymm (monotone_step hx) h1))
  have hf := (congrArg phaseStep ht).trans ((orbit_steady hs t).2.trans ht.symm)
  refine ⟨hf,?_⟩
  have hi : phaseStep^[n] x = x := Function.iterate_fixed hf n
  exact mul_right_cancel₀ (admitted_ne hx 0) ((congrFun (he.symm.trans hi) 0).trans
    (one_mul _).symm)

end TriOctagon.NPC
