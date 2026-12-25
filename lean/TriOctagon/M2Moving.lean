module

public import TriOctagon.M2Feedback

/-! The cubic change of gauge has no component in the critical direction. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Alternating (Tri)
open scoped ComplexConjugate

def pivot (x : U) (y : ℝ → Tri) (μ : ℝ → ℝ) (t : ℝ) :=
  Alternating.anchor (family x μ t) (driven x y μ t)
def output (x : U) (y : ℝ → Tri) (μ : ℝ → ℝ) (t : ℝ) :=
  Alternating.quotient (family x μ t) (y t)
def adjust (x z : U) (ν : ℝ) := BranchChart.dot x (slopeIm x z ν) / val x (dot u u)
def changeIm (x z : U) (ν : ℝ) (i : Site) := slopeIm x z ν i - adjust x z ν * x i

variable {x z : U} {v : R} {y : ℝ → Tri} {μ : ℝ → ℝ} {ν : ℝ}

theorem shift_dot {f : ℝ → U} {p : Site → FlipJet.Odd} {δ : U} (b : R)
    (h : ∀ i, Shift x (fun t => f t i) (p i) (δ i)) :
    Shift x (fun t => BranchChart.dot (fun i => val x (b i)) (f t))
      ⟨dot b (fun i => (p i).lin),dot b (fun i => (p i).cub)⟩
      (BranchChart.dot (fun i => val x (b i)) δ) :=
  (((h 0).scale (b 0)).add ((h 1).scale (b 1))).add ((h 2).scale (b 2))

theorem Input.pivot_real (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) :
    E2 (fun t => (pivot x y μ t).re) (val x (dot u u)) (val x (dot u (real₂ v))) := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  have H (i : Site) := (hy.driven h fx hp i).1.scale (x i)
  have hU (t : ℝ) : (family x μ t).u = x := rfl
  simp only [pivot,Alternating.anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
    Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton,hU,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← add_assoc]
  exact ((H 0).add (H 1)).add (H 2)

theorem Input.pivot_arg (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) :
    Shift x (fun t => (pivot x y μ t).arg) (gauge v) (adjust x z ν) := by
  have hi := shift_dot (x:=x) (f:=fun t i => (M2Series.driven x y μ t i).im)
    (p:=imag v) (δ:=slopeIm x z ν) u (fun i => (hy.driven h fx hp i).2)
  apply Shift.arg (Y:=pivot x y μ) (hy.pivot_real h fx hp) _ (positive_anchor h)
  simp only [pivot,BranchChart.on_plane]
  exact hi

theorem output_eq {t : ℝ} (hc : 0 < (pivot x y μ t).re) (i : Site) :
    (output x y μ t i).re = (driven x y μ t i).re*Real.cos (pivot x y μ t).arg +
      (driven x y μ t i).im*Real.sin (pivot x y μ t).arg ∧
    (output x y μ t i).im = (driven x y μ t i).im*Real.cos (pivot x y μ t).arg -
      Real.sin (pivot x y μ t).arg*(driven x y μ t i).re := by
  have hz : pivot x y μ t ≠ 0 := fun he => hc.ne' (congrArg Complex.re he)
  have hg : output x y μ t i =
      conj (pivot x y μ t / (‖pivot x y μ t‖ : ℂ)) * driven x y μ t i := rfl
  rw [hg,Complex.cos_arg hz,Complex.sin_arg]
  constructor <;> simp [div_eq_mul_inv,← Complex.ofReal_inv] <;> ring

theorem Input.moving (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) (i : Site) :
    E2 (fun t => (output x y μ t i).re) (x i) (val x (gaugedReal₂ v i)) ∧
    Shift x (fun t => (output x y μ t i).im) (gaugedImag v i) (changeIm x z ν i) := by
  obtain ⟨hr,hi⟩ := hy.driven h fx hp i
  have phase := hy.pivot_arg h fx hp
  have hr' := (hr.mul phase.cos).add (O3.mulOdd hi phase.sin)
  rw [mul_one,mul_one,add_zero] at hr'
  have co : E2 (fun t => Real.cos (pivot x y μ t).arg) (val x 1) (val x (gauge v).cos₂) := by
    rw [val_one]
    exact phase.cos
  have hi' := (hi.mulEven (a:=1) (b:=(gauge v).cos₂) co).diff
    (phase.sin.mulEven (a:=u i) (b:=real₂ v i) hr)
  rw [val_one,mul_one] at hi'
  have hh := (hy.pivot_real h fx hp).limit.eventually (lt_mem_nhds (positive_anchor h))
  constructor
  · apply hr'.congr
    filter_upwards [hh] with t ht using (output_eq ht i).1.symm
  · apply O3.congr hi'
    filter_upwards [hh] with t ht using (output_eq ht i).2.symm

theorem projected_change (h : Host x) (fx : Mu x x = x) (z : U) (ν : ℝ) :
    BranchChart.dot (mode x) (changeIm x z ν) =
      -BranchChart.dot (mode x) z - 9 * val x m₁ * ν := by
  have hh : BranchChart.dot (mode x) (changeIm x z ν) =
      (1 - 9*val x critical)*BranchChart.dot (mode x) (Mu x z) -
      9*ν*val x (dot η (M η)) + (common x z ν - adjust x z ν)*val x (dot η u) := by
    simp only [BranchChart.dot,mode,changeIm,slope_formula h,dot,sum,val_mul,val_add,u,val_coord]
    ring
  rw [hh,critical_action h,normal_component h,mul_zero,add_zero]
  unfold mode
  have hc : (1-9*val x critical)*val x m₁ = -1 := by simpa using (crossing h 0).1
  rw [left_mode h fx,← mul_assoc,hc]
  ring

theorem Input.moving_projection (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) :
    O3 (fun t => BranchChart.dot (mode x) (fun i => (output x y μ t i).im))
      (-1) (val x (projected v) - BranchChart.dot (mode x) z - 9 * val x m₁ * ν) := by
  have hp' := shift_dot (x:=x) (f:=fun t i => (output x y μ t i).im)
    (p:=gaugedImag v) (δ:=changeIm x z ν) η (fun i => (hy.moving h fx hp i).2)
  change O3 _ (val x (dot η (fun i => (gaugedImag v i).lin)))
    (val x (projected v) + BranchChart.dot (mode x) (changeIm x z ν)) at hp'
  rw [linear_projection h v,projected_change h fx] at hp'
  rw [show val x (projected v) - BranchChart.dot (mode x) z - 9 * val x m₁ * ν =
    val x (projected v) + (-BranchChart.dot (mode x) z - 9 * val x m₁ * ν) by ring]
  exact hp'

end TriOctagon.M2Series
