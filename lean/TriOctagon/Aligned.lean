module

public import TriOctagon.NPC

/-! The fixed prestage forces all admitted angles to agree. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Symmetry
open scoped Real

def realState (r : Site → ℝ) : Tri := fun i => (r i : ℂ)
def radial (x : Tri) : Site → ℝ := fun i => ‖x i‖
def profile (r : Site → ℝ) : Prop :=
  (∀ i, r i ∈ Set.Icc (9/10 : ℝ) (11/10)) ∧ stage (realState r) = realState r

theorem minimum_angle {x : Tri} (hx : Admitted x) (h : stage x = x) :
    ∃ t : ℝ, ∀ i, Lifted (x i) t := by
  obtain ⟨a,ha⟩ := admitted_arc hx
  choose θ hθ ht using ha
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ θ Finset.univ_nonempty
  have low (i) := hm i (Finset.mem_univ _)
  have small (i) : θ i - θ m < π := by linarith [(hθ i).2,(hθ m).1,Real.pi_pos]
  have nonneg (i) : 0 ≤ (frame (θ m) (x i)).im := by
    rw [frame_im (ht i)]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (low i)) (small i).le)
  have zero : (frame (θ m) (x m)).im = 0 := by rw [frame_im (ht m)]; simp
  have sum := stage_im x m (θ m)
  rw [h,zero] at sum
  have pos (i) (hne : θ i ≠ θ m) : 0 < (frame (θ m) (x i)).im := by
    rw [frame_im (ht i)]
    exact mul_pos (norm_pos_iff.mpr (admitted_ne hx _))
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_of_le_of_ne (low i) (Ne.symm hne))) (small i))
  refine ⟨θ m,fun i => ?_⟩
  have eq : θ i = θ m := by
    by_contra ne
    have p := pos i ne
    have three : ∀ i m : ZMod 3, i = m ∨ i = m-1 ∨ i = m+1 := by decide
    rcases three i m with rfl|rfl|rfl
    · exact ne rfl
    · linarith [nonneg (m+1)]
    · linarith [nonneg (m-1)]
  rw [← eq]
  exact ht i

theorem real_steady {r : Site → ℝ} (h : profile r) :
    Admitted (realState r) ∧ phaseStep (realState r) = realState r := by
  have hp (i) : 0 < r i := by linarith [(h.1 i).1]
  have hn (i) : ‖realState r i‖ = r i := by
    simp [realState,Complex.norm_real,abs_of_pos (hp i)]
  constructor
  · refine ⟨0,fun i : Site => ?_⟩
    rw [hn]
    exact ⟨(h.1 i).1,(h.1 i).2,0,⟨le_rfl,by linarith [Real.pi_pos]⟩,by simp [realState,rotor_zero]⟩
  · change sync (1/300) (stage (realState r)) = _
    rw [h.2]
    have ha (i) : (realState r i).arg = 0 := Complex.arg_ofReal_of_nonneg (hp i).le
    funext i
    simp [sync,turn,kick,pair,ha]

theorem orbit_steady {r : Site → ℝ} (h : profile r) (t : ℝ) :
    Admitted (rotate (rotor t) (realState r)) ∧
    phaseStep (rotate (rotor t) (realState r)) = rotate (rotor t) (realState r) := by
  obtain ⟨ha,hs⟩ := real_steady h
  refine ⟨rotate_admitted ha (rotor_norm t),?_⟩
  exact (step_rotate _ _ _ _ _ (rotor_norm t) (stage_nonzero ha)).trans
    (congrArg (rotate (rotor t)) hs)

theorem fixed_shape {x : Tri} (hx : Admitted x) (h : stage x = x) :
    profile (radial x) ∧ ∃ t : ℝ, x = rotate (rotor t) (realState (radial x)) := by
  obtain ⟨t,ht⟩ := minimum_angle hx h
  have he : x = rotate (rotor t) (realState (radial x)) := by
    funext i
    exact (ht i).trans (mul_comm _ _)
  refine ⟨⟨amplitude hx,?_⟩,t,he⟩
  have hq : rotate (rotor t) (stage (realState (radial x))) = rotate (rotor t) (realState (radial x)) :=
    (pre_rotate _ _ _ _ (rotor_norm t)).symm.trans ((congrArg stage he.symm).trans (h.trans he))
  funext i
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [rotor_norm]; norm_num : ‖rotor t‖ ≠ 0))
    (congrFun hq i)

theorem zero_increment {x : Tri} : prestageSq x = 0 ↔ stage x = x := by
  constructor
  · intro h
    funext i
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ‖stage x j-x j‖)).mp h i (Finset.mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  · intro h
    simp [prestageSq,h]

end TriOctagon.NPC
