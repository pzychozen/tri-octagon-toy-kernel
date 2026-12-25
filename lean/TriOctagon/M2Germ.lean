module

public import TriOctagon.M2Factor
public import TriOctagon.M2Divided
public import TriOctagon.ABCSmooth

/-! An analytic scalar germ of the native quotient under parabolic
scaling. The derivative here moves the parameter along the given curve. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Strip (V)

variable {x : U}

def joint (x : U) (p : ℝ × V) := BranchChart.q (Alternating.paper x (val x m₁) p.1) p.2

theorem joint_analytic (h : Host x) (fx : Mu x x = x) :
    AnalyticAt ℝ (joint x) (0,0) := by
  have hl := (regular h fx zero).self_of_nhds
  have he : curve x zero 0 = BranchChart.slice x 0 := by
    funext i
    apply Complex.ext <;> simp [curve,BranchChart.slice]
  have hk : Alternating.anchor (model x) (Alternating.F (model x) (curve x zero 0)) ≠ 0 :=
    fun hz => hl.2.ne' (congrArg Complex.re hz)
  have hr := hl.1
  rw [he] at hk hr
  have hs : ContDiffAt ℝ ⊤ Prod.fst ((0:ℝ),(0:V)) := by fun_prop
  have hz : ContDiffAt ℝ ⊤ Prod.snd ((0:ℝ),(0:V)) := by fun_prop
  exact ((ABC.smooth_proj x).contDiffAt.comp (0,0) (ABC.quotient_smooth
    (u:=x) (m:=val x m₁) hs ((ABC.smooth_slice x).contDiffAt.comp _ hz) hr hk)).analyticAt

def signal (x : U) (ν : ℝ) (t : ℝ) := read x (joint x (t^2*ν,trace x w t))

theorem signal_analytic (h : Host x) (fx : Mu x x = x) (ν : ℝ) :
    AnalyticAt ℝ (signal x ν) 0 := by
  have he : (0:ℝ)^2*ν = 0 := by ring
  have hz : trace x w 0 = 0 := by funext i; fin_cases i <;> norm_num [trace]
  have hj : ContDiffAt ℝ ⊤ (joint x) ((0:ℝ)^2*ν,trace x w 0) := by
    rw [he,hz]
    exact (joint_analytic h fx).contDiffAt
  have ht : ContDiff ℝ ⊤ (fun t : ℝ => (t^2*ν,trace x w t)) := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> norm_num [trace] <;> fun_prop
  have hr : ContDiff ℝ ⊤ (read x) := by unfold read; fun_prop
  exact (hr.contDiffAt.comp 0 (hj.comp 0 ht.contDiffAt)).analyticAt

theorem trace_input (x : U) : Input x w (0:U) (curve x w) := by
  constructor
  · intro i
    exact ⟨_,Bound.const 0,Eventually.of_forall (fun t => by simp [curve])⟩
  · intro i
    exact ⟨_,E2.const (val x (η i)),Eventually.of_forall fun t => rfl⟩

theorem signal_jet (h : Host x) (fx : Mu x x = x) (ν : ℝ) :
    O3 (signal x ν) (-1) (val x c - 9 * val x m₁ * ν) := by
  have hv : E2 (fun t : ℝ => t^2*ν) 0 ν :=
    ⟨_,Bound.const 0,Eventually.of_forall fun t => by ring⟩
  have H := (trace_input x).moving_projection h fx hv
  rw [show BranchChart.dot (mode x) 0 = 0 by simp [BranchChart.dot],sub_zero] at H
  apply H.congr
  refine Eventually.of_forall fun t => ?_
  have hu : (Alternating.paper x (val x m₁) (t^2*ν)).u = x := rfl
  rw [signal,joint,BranchChart.q,hu,slice_trace,read_proj]
  rfl

/-- Exact analytic remainder on each fixed-ν trace. -/
theorem analytic_germ (h : Host x) (fx : Mu x x = x) (ν : ℝ) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧
      (∀ t, signal x ν t = -t + (val x c - 9 * val x m₁ * ν)*t^3 + t^5*G t) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (signal x ν)
        (-1 + 3*(val x c - 9 * val x m₁ * ν)*t^2 + t^4*(5*G t + t*deriv G t)) t := by
  simpa only [neg_one_mul] using (signal_jet h fx ν).analytic (signal_analytic h fx ν)

theorem slope_remainder (h : Host x) (fx : Mu x x = x) (ν : ℝ) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      |deriv (signal x ν) t - (-1 + 3*(val x c - 9 * val x m₁ * ν)*t^2)| ≤ K * |t|^4 :=
  (signal_jet h fx ν).derivative_error (signal_analytic h fx ν)

end TriOctagon.M2Series
