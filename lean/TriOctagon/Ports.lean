module

public import TriOctagon.LoopLift

/-! GM04 and GM06. Source labels, instantaneous port ambiguity and
rank-two sampling on a *single* vector. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Loops
open Shell Readouts Equivariance
open scoped Real

def Kc : ℝ := Real.sqrt 3/12 + Real.sqrt 6/4
def radius : ℝ := Real.sqrt 7*Kc/(2*(1+Real.sqrt 3/2))
def axisY (i : ZMod 3) : Point :=
  if i = 0 then (0,1,0) else if i = 1 then (-Real.sqrt 3/2,-1/2,0) else (Real.sqrt 3/2,-1/2,0)
def nu (i : ZMod 3) := cross (axisY i) ez
def centre (o : Point) (w : ℝ) (i : ZMod 3) := o + (w*Kc) • axisY i
def plane (w : Point) : Point := (w.1,w.2.1,0)

private theorem h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem rotated_axes (i : ZMod 3) :
    let t := 2*π*i.val/3
    axisY i = (-Real.sin t,Real.cos t,0) := by
  have hv : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hv with rfl|rfl|rfl
  · simp [axisY]
  · norm_num [axisY, show (1:ZMod 3).val = 1 by decide,
      show 2*π/3 = π-π/3 by ring,Real.sin_pi_sub,Real.cos_pi_sub]
    ring
  · norm_num [axisY, show (2:ZMod 3).val = 2 by decide,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide,show 2*π*2/3 = π/3+π by ring,
      Real.sin_add_pi,Real.cos_add_pi]

theorem ordered (j : Point) : T j = j.1 • nu 2 + j.2.1 • nu 0 + j.2.2 • nu 1 := by
  rw [columns]
  norm_num [nu,axisY,cross,ez,tangent,normal,show (2:ZMod 3) ≠ 0 by decide,
    show (2:ZMod 3) ≠ 1 by decide]
  ring

theorem centre_injective {w : ℝ} (hw : 0 < w) (o : Point) :
    Function.Injective (centre o w) := by
  have h : Function.Injective axisY := by
    intro i j h
    have three : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have hs : 0 < Real.sqrt 3 := by positivity
    rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
      first | rfl | (norm_num [axisY,show (2:ZMod 3) ≠ 0 by decide,
        show (2:ZMod 3) ≠ 1 by decide] at h)
    all_goals exfalso; linarith
  have hk : w*Kc ≠ 0 := by unfold Kc; positivity
  exact fun _ _ he => h (smul_right_injective _ hk (add_left_cancel he))

theorem placement (o : Point) (z : ℝ) {w : ℝ} (hw : 0 < w) :
    let ex : Point := (1,0,0)
    let ey : Point := (0,1,0)
    let receiver := o + z • ex
    2*(1+Real.sqrt 3/2)*(w*radius) = w*Real.sqrt 7*Kc ∧
    centre receiver w 0 = centre o w 0 + z • ex ∧
    receiver = centre receiver w 0 - (w*Kc) • ey ∧ centre receiver w 0 ≠ receiver := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · unfold radius
    field_simp
  · simp only [centre,add_right_comm]
  · simp [centre,axisY]
  · have h : 0 < w*Kc := by unfold Kc; positivity
    simpa [centre,axisY] using h.ne'

def sample (v : Point) : Point := (dot (nu 2) v,dot (nu 0) v,dot (nu 1) v)

theorem projector (v : Point) : (2/3:ℝ) • T (sample v) = plane v := by
  norm_num [sample,nu,axisY,dot,cross,ez,T,plane,show (2:ZMod 3) ≠ 0 by decide,
    show (2:ZMod 3) ≠ 1 by decide]
  exact ⟨by ring,by linear_combination v.2.1/3*h3⟩

theorem same_samples (v w : Point) : sample v = sample w ↔ plane v = plane w := by
  constructor
  · intro h
    rw [← projector,← projector w,h]
  · intro h
    have a : v.1 = w.1 := (congrArg Prod.fst h : (plane v).1 = (plane w).1)
    have b : v.2.1 = w.2.1 := (congrArg (fun x : Point => x.2.1) h : (plane v).2.1 = (plane w).2.1)
    norm_num [sample,nu,axisY,dot,cross,ez,a,b,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide]

theorem rotated_projector (Q : Point ≃ₗ[ℝ] Point) (v : Point) :
    Q ((2/3:ℝ) • T (sample (Q.symm v))) = Q (plane (Q.symm v)) := by rw [projector]

def old (g t : ℝ) (x : Triad) : ℝ × ℝ :=
  let v := channels x
  let y := Real.sin t*v.1+Real.cos t*v.2.1
  (g*(2*y+Real.sqrt 3*v.2.2)/Real.sqrt 7,g*(2*y-Real.sqrt 3*v.2.2)/Real.sqrt 7)

def hidden (t : ℝ) : Triad := fun i =>
  if i = 0 then ⟨0,-Real.sin t⟩ else if i = 1 then ⟨0,-Real.cos t⟩ else 1

theorem blind (g t : ℝ) :
    intensity (hidden t) = 2 ∧ intensity (mirror (hidden t)) = 2 ∧
    old g t (hidden t) = 0 ∧ old g t (mirror (hidden t)) = 0 ∧
    W (mirror (hidden t)) = -W (hidden t) ∧
    axialSq (hidden t) = 1+Real.sin (2*t)/2 ∧ 1/2 ≤ axialSq (hidden t) := by
  have hm (x : Triad) : W (mirror x) = -W x := by
    simp [W,(readouts _).1,(mirror_signed _).1,(mirror_signed _).2.1]
  have h1 : intensity (hidden t) = 2 := by
    norm_num [intensity,hidden,Complex.normSq_apply,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide]
    linear_combination Real.sin_sq_add_cos_sq t
  have ha : axialSq (hidden t) = 1+Real.sin (2*t)/2 := by
    norm_num [axialSq,wx,wy,cA,cB,cC,Readouts.area,hidden,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide,Real.sin_two_mul]
    linear_combination (Real.cos t)^2/4*h3 + Real.sin_sq_add_cos_sq t
  refine ⟨h1,by simpa [intensity,mirror] using h1,?_,?_,hm _,ha,?_⟩
  · norm_num [old,channels,cA,cB,cC,Readouts.area,hidden,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide,Prod.ext_iff,mul_comm (Real.cos t) (Real.sin t)]
  · norm_num [old,channels,cA,cB,cC,Readouts.area,hidden,mirror,show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide,Prod.ext_iff,mul_comm (Real.cos t) (Real.sin t)]
  · rw [ha]
    linarith [Real.neg_one_le_sin (2*t)]

theorem no_decoder (g t : ℝ) : ¬ ∃ d : ℝ × ℝ → Point, ∀ x, d (old g t x) = W x := by
  rintro ⟨d,hd⟩
  obtain ⟨_,_,h,k,hm,_,ha⟩ := blind g t
  have hh := (hd (hidden t)).symm
  rw [h,← k,hd,hm] at hh
  rw [W,(readouts _).1] at hh
  simp [Prod.ext_iff] at hh
  unfold axialSq at ha
  rw [show wx (hidden t) = 0 by linarith [hh.1],show wy (hidden t) = 0 by linarith [hh.2]] at ha
  norm_num at ha

end TriOctagon.Loops
