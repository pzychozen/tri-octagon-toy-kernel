module

public import TriOctagon.ABCGlue
public import TriOctagon.ABCAtZero
public import TriOctagon.StripEndpoint

/-! The positively oriented normalization from ABC §4 applied to the
actual native quotient. At onset use the explicit slaved Taylor equation.
The continuity and enclosure obligations there are explicit inputs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip BranchPatches Alternating FlipArithmetic Metric Set Filter Topology
open scoped ComplexConjugate

def model (u : U) (μ : ℝ) := paper u (val u FlipJet.m₁) μ
def ν (x : V) := unscale x 4
def t (μ : ℝ) (x : V) := μ / ν x

def chart (u : U) (μ : ℝ) (x : V) : V :=
  ![t μ x * unscale x 0, t μ x * unscale x 1, t μ x * unscale x 2,
    Real.sqrt (t μ x) * (val u FlipJet.q₁ - t μ x * unscale x 3 * val u FlipJet.q₂),
    Real.sqrt (t μ x) * (val u FlipJet.q₂ + t μ x * unscale x 3 * val u FlipJet.q₁)]

def projection (u : U) (z : V) := val u FlipJet.q₁ * z 3 + val u FlipJet.q₂ * z 4
def ordinary (u : U) (μ : ℝ) (x : V) : V := fun i =>
  (BranchChart.q (model u μ) (chart u μ x) i - reflect (chart u μ x) i) /
  (if i.val < 3 then t μ x else Real.sqrt (t μ x)^3)
def residual (u : U) (μ : ℝ) (x : V) : V :=
  if μ = 0 then limiting u x else ordinary u μ x
def branch (u : U) (f : ℝ → V) (μ : ℝ) := chart u μ (f μ)
def positive := Ioc (0:ℝ) (1/200)

variable {u : U} {x : V} {μ : ℝ} {f : ℝ → V}

theorem projection_chart (hu : Host u) (μ : ℝ) (x : V) :
    projection u (chart u μ x) = Real.sqrt (t μ x) := by
  have he := (FlipJet.eigensystem hu).1
  norm_num [projection,chart]
  linear_combination Real.sqrt (t μ x) * he

theorem equivalent (hm : 0 < μ) (hn : 0 < ν x) :
    residual u μ x = 0 ↔ BranchChart.q (model u μ) (chart u μ x) = reflect (chart u μ x) := by
  have ht : 0 < t μ x := div_pos hm hn
  rw [residual,ite_eq_right hm.ne',funext_iff,funext_iff]
  apply forall_congr'
  intro i
  have hd : (if i.val < 3 then t μ x else Real.sqrt (t μ x)^3) ≠ 0 := by
    split <;> positivity
  rw [ordinary,Pi.zero_apply,div_eq_zero_iff,or_iff_left hd,sub_eq_zero]

theorem nu_bound {R : Field} (hf : Graph R f) (ht : μ ∈ corridor) :
    219/10000 ≤ ν (f μ) := by
  norm_num [ν,unscale,units,weight]
  linarith only [(graph_bounds hf ht).2.1]

theorem nu_pos {R : Field} (hf : Graph R f) (ht : μ ∈ corridor) : 0 < ν (f μ) :=
  lt_of_lt_of_le (by norm_num) (nu_bound hf ht)

theorem included (ht : μ ∈ positive) : μ ∈ corridor := ⟨ht.1.le,ht.2⟩

theorem oriented (hu : Host u) (hf : Graph (residual u) f) (ht : μ ∈ positive) :
    BranchChart.q (model u μ) (branch u f μ) = reflect (branch u f μ) ∧
    0 < projection u (branch u f μ) := by
  have hn := nu_pos hf (included ht)
  refine ⟨(equivalent ht.1 hn).mp (graph_bounds hf (included ht)).1,?_⟩
  rw [branch,projection_chart hu]
  exact Real.sqrt_pos.mpr (div_pos ht.1 hn)

theorem collapsed (u : U) (f : ℝ → V) : branch u f 0 = 0 := by
  funext i
  fin_cases i <;> norm_num [branch,chart,t]

theorem continuous {R : Field} (hf : Graph R f) (u : U) :
    ContinuousOn (branch u f) corridor := by
  have hc (j : I) : ContinuousOn (fun μ => unscale (f μ) j) corridor :=
    ((continuous_apply j).comp_continuousOn hf.1).mul continuousOn_const
  have ht : ContinuousOn (fun μ => t μ (f μ)) corridor :=
    continuousOn_id.div (hc 4) (fun _ hs => (nu_pos hf hs).ne')
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ht.mul (hc 0)
  · exact ht.mul (hc 1)
  · exact ht.mul (hc 2)
  · exact ht.sqrt.mul (continuousOn_const.sub ((ht.mul (hc 3)).mul continuousOn_const))
  · exact ht.sqrt.mul (continuousOn_const.add ((ht.mul (hc 3)).mul continuousOn_const))

theorem refined_onset {R : Field} (hi : Inputs R) (hf : Graph R f)
    (h : Holds onsetResidual (R 0 (vector onsetTarget))) :
    dist (f 0) (vector onsetTarget) ≤ 3/10^8 := by
  have ht : (0:ℝ) ∈ interval 0 := by norm_num [interval,node]
  obtain ⟨hx,hr⟩ := hf.2 0 (by decide) _ ht
  exact refine_target (pass ⟨0,by decide⟩) (hi 0 (by decide)) ht hx hr onset_pass h

theorem refined_end {R : Field} (hi : Inputs R) (hf : Graph R f)
    (h : Holds endpointResidual (R (1/200) (vector endpointTarget))) :
    dist (f (1/200)) (vector endpointTarget) ≤ 3/10^8 := by
  have ht : (1/200:ℝ) ∈ interval 127 := by norm_num [interval,node]
  obtain ⟨hx,hr⟩ := hf.2 127 (by decide) _ ht
  exact refine_target (pass ⟨127,by decide⟩) (hi 127 (by decide)) ht hx hr endpoint_pass h

end TriOctagon.ABC
