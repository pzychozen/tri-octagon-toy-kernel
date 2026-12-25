module

public import TriOctagon.Sectors
public import TriOctagon.Relaxation

/-!
# RET-02. A finite unit-multiplier return meeting the closed sixty-degree sector is fixed.

Once the phases align, a positive minimum below 0.9 would strictly increase
over a return. This places the aligned stage in the domain of the previously
proved descent theorem.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Sectors
open Native Bearings Symmetry Returning
open scoped Real

theorem aligned_step {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {t : ℝ} (ht : ∀ i, Lifted (x i) t) (i : ZMod 3) :
    Lifted (phaseStep x i) t ∧ ‖phaseStep x i‖ = NPC.aligned (fun j => ‖x j‖) i := by
  let r := fun j => ‖x j‖
  have h (j : ZMod 3) : stage x j = (NPC.aligned r j : ℂ) * rotor t := by
    rw [stage_eq, NPC.aligned]
    change (coeff j (r j):ℂ)*x j + (x (j-1)+x (j+1))/60 = _
    rw [show x j = (r j:ℂ)*rotor t from ht j, show x (j-1) = (r (j-1):ℂ)*rotor t from ht _,
      show x (j+1) = (r (j+1):ℂ)*rotor t from ht _]
    push_cast
    ring
  have hp (j : ZMod 3) : 0 < NPC.aligned r j := by
    have hr (k : ZMod 3) : 0 < r k := norm_pos_iff.mpr (hn k)
    exact add_pos (mul_pos (coeff_pos (hx.trans cap_small.le) j) (hr j))
      (div_pos (add_pos (hr _) (hr _)) (by norm_num))
  have hm (j : ZMod 3) : ‖stage x j‖ = NPC.aligned r j := by
    rw [h,norm_mul,rotor_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp j)]
  have hz (j : ZMod 3) : stage x j ≠ 0 := norm_pos_iff.mp ((hp j).trans_eq (hm j).symm)
  have hv (j : ZMod 3) : Lifted (stage x j) t := by rw [Lifted,hm,h]
  have hk : kick (1/300) (stage x) i = 0 := by
    rw [kick,pair_lifted (hv i) (hv _) (hz i) (hz _),pair_lifted (hv i) (hv _) (hz i) (hz _)]
    simp
  have hu : phaseStep x i = stage x i := by
    change turn (stage x i) (kick _ (stage x) i) = _
    rw [hk,turn_zero]
  rw [hu]
  exact ⟨hv i,hm i⟩

theorem minimum_step {x : Tri} (hx : ‖x‖ ≤ cap)
    {t : ℝ} (ht : ∀ i, Lifted (x i) t)
    {m : ℝ} (hp : 0 < m) (hu : m < 9/10) (hm : ∀ i, m ≤ ‖x i‖) (i : ZMod 3) :
    Lifted (phaseStep x i) t ∧ m < ‖phaseStep x i‖ := by
  obtain ⟨h,he⟩ := aligned_step hx (fun j => norm_pos_iff.mp (hp.trans_le (hm j))) ht i
  refine ⟨h,?_⟩
  rw [he, NPC.aligned]
  let r := ‖x i‖
  have h₁ : m ≤ r := hm i
  have h₂ : r ≤ cap := (norm_le_pi_norm x i).trans hx
  have h₃ : r ≤ 11/10 := by nlinarith [cap_sq,show K < (11/10)^2 by norm_num [K]]
  have h₄ : 0 ≤ (r-m)*(1-1/30+(phaseWells i-(r^2+r*m+m^2))/10) := by
    apply mul_nonneg (sub_nonneg.mpr h₁)
    nlinarith [(phaseWells_bounds i).1]
  have h₅ := mul_pos (show 0 < phaseWells i-m^2 by nlinarith [(phaseWells_bounds i).1]) hp
  change m < coeff i r*r + _
  unfold coeff
  linarith [hm (i-1),hm (i+1)]

theorem minimum_return {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {t : ℝ} (ht : ∀ i, Lifted (x i) t) {p : ℕ} (hp : 0 < p)
    {μ : ℂ} (hu : ‖μ‖ = 1) (he : phaseStep^[p] x = rotate μ x) :
    ∀ i, 9/10 ≤ ‖x i‖ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have hm (i : ZMod 3) : ‖x j‖ ≤ ‖x i‖ := hj i (Finset.mem_univ _)
  have hlo : (9:ℝ)/10 ≤ ‖x j‖ := by
    by_contra! hb
    have h₀ := norm_pos_iff.mpr (hn j)
    have h (n : ℕ) : ∀ i, Lifted (phaseStep^[n+1] x i) t ∧ ‖x j‖ < ‖phaseStep^[n+1] x i‖ := by
      induction n with
      | zero => exact minimum_step hx ht h₀ hb hm
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact minimum_step (iter_bound le_rfl cap_small.le hx (n+1)) (fun i => (ih i).1)
          h₀ hb (fun i => (ih i).2.le)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have ha := (h n j).2
    simp [he,rotate,hu] at ha
  exact fun i => hlo.trans (hm i)

theorem at_start {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {a b : ℝ} (ha : Arc x a b) (hw : b-a ≤ π/3)
    {p : ℕ} (hp : 0 < p) {μ : ℂ} (hu : ‖μ‖ = 1) (he : phaseStep^[p] x = rotate μ x) :
    phaseStep x = x ∧ μ = 1 := by
  obtain ⟨t,ht⟩ := aligned_return hx hn ha hw hp hu he
  have hl := minimum_return hx hn ht hp hu he
  have hcap : cap ≤ 11/10 := by nlinarith [cap_sq,show K < (11/10)^2 by norm_num [K]]
  apply NPC.no_nontrivial_return _ hp hu he
  refine ⟨t,fun i => ⟨hl i,((norm_le_pi_norm x i).trans hx).trans hcap,t,?_,ht i⟩⟩
  exact ⟨le_rfl,by linarith [Real.pi_pos]⟩

/-- A sector entrance at any cyclic stage suffices. -/
theorem fixed {x : Tri} (hx : ‖x‖ ≤ 3) {p : ℕ} (hp : 0 < p)
    (hr : Coherence.Regular (1/10) (1/60) (1/300) phaseWells x p)
    {μ : ℂ} (hu : ‖μ‖ = 1) (he : phaseStep^[p] x = rotate μ x)
    {t : ℕ} (ht : t < p) {a b : ℝ} (ha : Arc (phaseStep^[t] x) a b) (hw : b-a ≤ π/3) :
    phaseStep x = x ∧ μ = 1 := by
  have hn (m : ℕ) (hm : m < p) (i : ZMod 3) : phaseStep^[m+1] x i ≠ 0 := by
    rw [Function.iterate_succ_apply']
    apply norm_ne_zero_iff.mp
    rw [phaseStep,norm_step]
    exact norm_ne_zero_iff.mpr (hr m hm i)
  have nz (i : ZMod 3) : phaseStep^[t] x i ≠ 0 := by
    cases t with
    | zero =>
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      have h := hn n (by omega) i
      rw [he,rotate] at h
      exact right_ne_zero_of_mul h
    | succ n => exact hn n (by omega) i
  have cyc : phaseStep^[p] (phaseStep^[t] x) = rotate μ (phaseStep^[t] x) := by
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,he]
    exact Coherence.block_rotate hr hu t ht.le
  obtain ⟨h,hμ⟩ := at_start (cap_return hp hx hu he t) nz ha hw hp hu cyc
  have he' : phaseStep^[p] x = x := by rw [he,hμ]; funext i; simp [rotate]
  have heq := Function.iterate_fixed h (p-t)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel ht.le,he'] at heq
  exact ⟨by rw [← heq] at h; exact h,hμ⟩

end TriOctagon.Sectors
