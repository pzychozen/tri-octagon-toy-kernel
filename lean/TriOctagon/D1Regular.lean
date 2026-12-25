module

public import TriOctagon.D1Implicit
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Joint analytic regularity at the entire line of twisted references.
No use of differentiability of an argument at a zero or a branch cut. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped ComplexConjugate

abbrev Input := Param × Unknown
def inputStage (v : Input) := stage v.1.1 v.1.2 (w v.2)

theorem amp_smooth (i : Site) :
    ContDiff ℝ ⊤ (fun v : Input => amp v.1.2 (w v.2) i) := by
  simp only [amp,Complex.normSq_apply,w,Pi.add_apply,Pi.one_apply]
  fun_prop

theorem stage_smooth (i : Site) : ContDiff ℝ ⊤ (fun v : Input => inputStage v i) := by
  have ha := amp_smooth i
  unfold inputStage stage
  apply ContDiff.add
  · unfold w; fun_prop
  · exact ContDiff.mul (by fun_prop) ha

theorem open_good (h : ℝ) : ∀ᶠ z in 𝓝 (((h,0):Param),(0:Unknown)), good z.1 z.2 := by
  unfold good
  apply Eventually.and _ (Eventually.and _ _)
  · rw [eventually_all]
    intro i
    have hc : Continuous (fun v : Input => (w v.2 i).re) := by unfold w; fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by simp)
  · rw [eventually_all]
    intro i
    exact (stage_smooth i).continuous.continuousAt.eventually_ne (by simp [inputStage])
  · have hc : Continuous (fun v : Input => |v.1.1*v.2.2|) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using Real.pi_pos)

theorem sine_smooth (h : ℝ) (i j : Site) :
    ContDiffAt ℝ ⊤ (fun v : Input => sine (inputStage v i) (inputStage v j))
      ((h,0),0) := by
  have hi := (stage_smooth i).contDiffAt (x := (((h,0):Param),(0:Unknown)))
  have hj := (stage_smooth j).contDiffAt (x := (((h,0):Param),(0:Unknown)))
  apply ContDiffAt.div
  · fun_prop
  · exact (hi.norm ℂ (by simp [inputStage])).mul (hj.norm ℂ (by simp [inputStage]))
  · simp [inputStage]

theorem dose_smooth (h : ℝ) (i : Site) :
    ContDiffAt ℝ ⊤ (fun v : Input => dose (inputStage v) i) ((h,0),0) := by
  have hi := sine_smooth h i (i-1)
  have hj := sine_smooth h i (i+1)
  unfold dose triple
  fun_prop

theorem smooth (h : ℝ) : ContDiffAt ℝ ⊤ (pack residual) ((h,0),0) := by
  unfold pack residual
  refine ContDiffAt.prodMk (by fun_prop) (ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) ?_)
  · intro i
    apply (amp_smooth i).contDiffAt.add
    refine ContDiffAt.mul (by unfold w; fun_prop) ?_
    let f (v : Input) := (v.1.1,dose (inputStage v) i - v.2.2)
    have hf : ContDiffAt ℝ ⊤ f ((h,0),0) :=
      ContDiffAt.prodMk (by fun_prop) ((dose_smooth h i).sub (by fun_prop))
    exact (E_analytic (f ((h,0),0)).1 (f ((h,0),0)).2).comp ((h,0),0) (f := f) hf
  · simp only [NormalForms.sum3]
    fun_prop

end TriOctagon.D1
