module

public import TriOctagon.PhaseScaleBound

/-! A uniform angle chart allowing the initial direction itself to vary. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open Metric

abbrev Frame := Tri × Tri
def frame (φ : ℝ) : Frame := (fun i => q φ i,fun i => perp φ i)
def pairing (p : P) (v : Tri) :=
  det p 1 2 * v 0 + det p 2 0 * v 1 + det p 0 1 * v 2
def argument (a : P × Frame) := -pairing a.1 a.2.1 / pairing a.1 a.2.2
def obs (a : P × Frame) := Complex.arctan (argument a)
def atFrame (φ : ℝ) (p : P) := (p,frame φ)

theorem obs_smooth (φ : ℝ) (z : ℂ) :
    ContDiffAt ℂ 1 obs (atFrame φ (origin φ z)) ∧
    obs (atFrame φ (origin φ z)) = 0 := by
  have ha : argument (atFrame φ (origin φ z)) = 0 := by
    change -project (origin φ z) (q φ) / project (origin φ z) (perp φ) = 0
    simp [project_origin,(spin_q φ).1]
  have hm : ContDiffAt ℂ 1 argument (atFrame φ (origin φ z)) := by
    unfold argument
    apply ContDiffAt.div
    · unfold pairing det; fun_prop
    · unfold pairing det; fun_prop
    · exact denominator φ (z:=z)
  have h := arg_smooth
  rw [← ha] at h
  refine ⟨h.contDiffAt.comp _ hm,?_⟩
  simp [obs,ha,Complex.arctan]

theorem frame_compact : IsCompact (Set.range frame) := by
  have hc : Continuous frame := by
    apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;>
      simp only [perp,q,Angular.root] <;> split_ifs <;> fun_prop
  have he : Set.range frame = frame '' Set.Icc 0 (2*Real.pi) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨φ,rfl⟩
    have hp : 0 < 2*Real.pi := by positivity
    refine ⟨toIcoMod hp 0 φ,?_,?_⟩
    · simpa using (Set.Ico_subset_Icc_self (toIcoMod_mem_Ico hp 0 φ))
    · have e (a : ℝ) (n : ℤ) : q (a - n*(2*Real.pi)) = q a := by
        funext i
        simp [q,Angular.root,Real.sin_sub_int_mul_two_pi,Real.cos_sub_int_mul_two_pi]
      unfold toIcoMod frame perp
      rw [zsmul_eq_mul,e,sub_add_eq_add_sub,e]
  rw [he]
  exact isCompact_Icc.image hc

def Good (g ε φ : ℝ) (p : P) := ContDiffAt ℂ 1 (step g ε) p ∧
  ContDiffAt ℂ 1 (observe φ) p ∧ b g p ≠ 0 ∧ (∀ i, B g ε p i ≠ 0) ∧
  1 < (project p (perp φ)).re ∧ ‖observe φ p‖ < 1

theorem near {z : ℂ} (ε : ℝ) (hb : b g (origin φ z) ≠ 0) :
    ∀ᶠ a in 𝓝 (atFrame φ (origin φ z)), ∀ ψ : ℝ, a.2 = frame ψ → Good g ε ψ a.1 := by
  have h (p : P) (i : Site) : B g ε (zeroed p) i ≠ 0 :=
    (B_zeroed _ _ _ _).trans_ne one_ne_zero
  have ha : ∀ᶠ p in 𝓝 (origin φ z), ∀ i, B g ε p i ≠ 0 :=
    eventually_all.mpr fun i => (cB i).continuousAt.eventually_ne (h (origin φ z) i)
  have hu := ((smooth (ε:=ε) hb).eventually (by simp)).and
    ((cb.continuousAt.eventually_ne hb).and ha)
  have hm : Continuous (fun a : P × Frame => (pairing a.1 a.2.2).re) := by
    unfold pairing det; fun_prop
  have hp : 1 < (pairing (origin φ z) (frame φ).2).re := by
    change 1 < (project (origin φ z) (perp φ)).re
    rw [project_origin,(spin_perp φ).1,Complex.ofReal_re]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  obtain ⟨h1,h2⟩ := obs_smooth φ z
  have hd : Tendsto Prod.fst (𝓝 (atFrame φ (origin φ z))) (𝓝 (origin φ z)) :=
    continuous_fst.tendsto _
  filter_upwards [hd.eventually hu,h1.eventually (by simp),
    h1.continuousAt.norm.eventually (gt_mem_nhds (show ‖obs (atFrame φ (origin φ z))‖ < 1 by
      rw [h2,norm_zero]; norm_num)),(hm.tendsto (atFrame φ (origin φ z))).eventually
      (lt_mem_nhds hp)] with a h3 h4 h5 h6 ψ he
  rcases a with ⟨p,u⟩
  change u = frame ψ at he
  subst u
  exact ⟨h3.1,h4.comp p (f:=atFrame ψ) (by unfold atFrame; fun_prop),
    h3.2.1,h3.2.2,h6,h5⟩

end TriOctagon.PhaseScale
