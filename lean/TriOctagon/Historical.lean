module

public import TriOctagon.Graph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! HISTORY §§3–4. Equality of ideal simultaneous triad recurrences.
Profiles are literal historical-v1 coefficients. No arithmetic model for
floating signed zero or archived runtime is assumed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Historical
open Native Real
abbrev Site := ZMod 3
abbrev Tri := State 3
inductive Profile | scaled | soft | simple

def wells : Profile → Wells 3
  | .scaled => fun i => if i = 0 then 1 else if i = 1 then 12208964704604097/10^16
      else 635310346037241/10^14
  | .soft => fun i => if i = 0 then 1 else if i = 1 then 1104941840306724/10^15
      else 252053634379122/10^14
  | .simple => fun i => if i = 0 then 7/10 else if i = 1 then 1 else 13/10

def angle (θ : ℝ) (z : ℂ) := if z = 0 then θ else z.arg
def L (i j : Site) : ℂ := if i = j then -2 else 1
def stage (k : Wells 3) (x : Tri) (i : Site) :=
  x i + (1/20:ℂ)*x i*((k i - ‖x i‖^2:ℝ):ℂ) + (1/5:ℂ)*∑ j, L i j*x j
def offset (θ : ℝ) (v : Tri) (i : Site) :=
  (1/1000:ℝ)*∑ j ∈ Finset.univ.erase i, sin (3*(angle θ (v j) - angle θ (v i)))
def polar (k : Wells 3) (x : Tri) (i : Site) :=
  let v := stage k x
  (‖v i‖:ℂ) * Complex.exp (((angle 0 (v i) + offset 0 v i:ℝ):ℂ)*Complex.I)

theorem L_action (x : Tri) (i : Site) : ∑ j, L i j*x j = lap x i := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  rw [he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
    Graph.lap_total,Graph.total]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl <;> norm_num [L,show (2:Site) ≠ 0 by decide,
    show (2:Site) ≠ 1 by decide,show (0:Site) ≠ 2 by decide,show (1:Site) ≠ 2 by decide] <;> ring

theorem matched_stage (k : Wells 3) (x : Tri) : stage k x = pre (1/20) (1/5) k x := by
  funext i
  rw [stage,L_action,pre]
  push_cast
  rfl

theorem others (i : Site) (f : Site → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = f (i-1) + f (i+1) := by
  have he : Finset.univ.erase i = {i-1,i+1} := by revert i; decide
  have hn : i-1 ∉ ({i+1} : Finset Site) := by revert i; decide
  rw [he,Finset.sum_insert hn,Finset.sum_singleton]

theorem canonical (z : ℂ) : angle 0 z = z.arg := by
  by_cases h : z = 0 <;> simp [angle,h]

theorem matched_phase (v : Tri) (i : Site) : offset 0 v i = kick (1/1000) v i := by
  simp only [offset,others,canonical,kick,pair]

theorem matched (k : Wells 3) : polar k = step (1/20) (1/5) (1/1000) k := by
  funext x i
  simp only [polar,matched_stage,canonical,matched_phase,step,sync,turn_eq_polar]

theorem trajectories (t : ℕ) (a : Profile) (x : Tri) :
    (polar (wells a))^[t] x = (step (1/20) (1/5) (1/1000) (wells a))^[t] x ∧
    (polar (wells a))^[t] x = (extended (1/20) (1/5) (1/1000) (wells a) 0 0)^[t] x := by
  have h : extended (1/20) (1/5) (1/1000) (wells a) 0 0 =
      step (1/20) (1/5) (1/1000) (wells a) := funext (deterministic_specialization _ _ _ _)
  rw [matched,h]
  exact ⟨rfl,rfl⟩

/-- Historical simple and current L01 disagree already at the all-ones input. -/
theorem changed_profile :
    polar (wells .simple) (fun _ => 1) ≠ step (1/20) (1/5) (1/1000) (fun _ => 1) (fun _ => 1) := by
  rw [matched]
  intro h
  have hn := congrArg (fun z : Tri => ‖z 0‖) h
  simp only [norm_step] at hn
  apply_fun (fun t : ℝ => t^2) at hn
  norm_num [← Complex.normSq_eq_norm_sq,pre,lap,wells,Complex.normSq_apply] at hn

/-- A change in the convention for a zero neighbour can affect a nonzero
site. The comparison takes place at the synchronization stage. -/
theorem zero_angle :
    let v : Tri := fun i => if i = 0 then 0 else Complex.I
    offset 0 v 1 = 1/1000 ∧ offset π v 1 = -1/1000 ∧
      turn (v 1) (offset 0 v 1) ≠ turn (v 1) (offset π v 1) := by
  let v : Tri := fun i => if i = 0 then 0 else Complex.I
  have hz (θ : ℝ) : offset θ v 1 = 1/1000*sin (3*(θ-π/2)) := by
    rw [offset,others]
    simp [v,angle,Complex.arg_I,show (1:Site)+1 ≠ 0 by decide]
  have h₀ : offset 0 v 1 = 1/1000 := by
    rw [hz,zero_sub,sin_three_mul,sin_neg,sin_pi_div_two]; norm_num
  have hπ : offset π v 1 = -1/1000 := by
    rw [hz,show π-π/2=π/2 by ring,sin_three_mul,sin_pi_div_two]; norm_num
  refine ⟨h₀,hπ,?_⟩
  change turn (v 1) (offset 0 v 1) ≠ turn (v 1) (offset π v 1)
  rw [h₀,hπ,neg_div,turn,turn]
  intro he
  have ha := congrArg Complex.im (mul_left_cancel₀ (by simp [v] : v 1 ≠ 0) he)
  rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,sin_neg] at ha
  linarith [sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ)<1/1000) (by linarith [Real.two_le_pi])]

end TriOctagon.Historical
