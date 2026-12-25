module

public import TriOctagon.ABCParam

/-! The radius corrections represented by the exact expression language
include a dense set. Smoothness is checked before dividing by amplitude. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

def representable (u : U) := {x : V | ∃ v : FlipJet.R, ∀ j, val u (v j) / 2 = realPart x j}

theorem dense_corrections (u : U) : Dense (representable u) := by
  have h : DenseRange (Pi.map (fun _ : I => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply Dense.mono _ h
  rintro _ ⟨z,rfl⟩
  let r (i : I) : ℚ := 2 * z i * (weight i : ℚ) / 10000
  let code (q : ℚ) := E.rat q.num q.den
  have hv (q : ℚ) : val u (code q) = (q:ℝ) := by
    simp [code,val,Rat.cast_def]
  refine ⟨fun j => code (r (StripGraph.coord j)),fun j => ?_⟩
  rw [hv]
  simp only [r,realPart,unscale,units,Pi.map]
  push_cast
  ring

theorem limiting_continuous (u : U) (i : I) :
    Continuous (fun z => limiting u z i) := by
  fin_cases i <;>
    norm_num [limiting,radial,FlipJet.radialMap,FlipJet.sumR,source,realPart,unscale] <;>
    fun_prop

theorem arc_smooth (u : U) :
    ContDiff ℝ ⊤ (fun p : ℝ × V => arcAt u p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> norm_num [arcAt,unscale] <;> fun_prop

theorem numerator_smooth {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) (y : V) (i : I) :
    ContDiffAt ℝ ⊤ (fun p => numeratorAt u p i) (0,y) := by
  let H := fun p : ℝ × V => (p.1^2*ν p.2,arcAt u p.1 p.2)
  have hf : ContDiff ℝ ⊤ H :=
    ContDiff.prodMk (by unfold ν unscale; fun_prop) (arc_smooth u)
  have hz : H (0,y) = (0,0) := by
    refine Prod.ext (by simp [H]) ?_
    change arcAt u 0 y = 0
    funext j
    fin_cases j <;> norm_num [arcAt]
  have hq : ContDiffAt ℝ ⊤ (M2Series.joint u) (H (0,y)) := by
    rw [hz]; exact (M2Series.joint_analytic hu fx).contDiffAt
  exact contDiffAt_pi.mp ((hq.comp _ hf.contDiffAt).sub
    (reflect.contDiff.contDiffAt.comp _ (arc_smooth u).contDiffAt)) i

def extended (u : U) (a : ℝ) (x : V) : V := fun i =>
  if a = 0 then limiting u x i else numeratorAt u (a,x) i / a^(power i)

theorem extended_zero (u : U) : extended u 0 = limiting u := by
  funext x i; simp [extended]

theorem projection_arc {u : U} (hu : Host u) (a : ℝ) (x : V) :
    projection u (arcAt u a x) = a := by
  have he := (FlipJet.eigensystem hu).1
  norm_num [projection,arcAt]
  linear_combination a * he

theorem extended_iff (u : U) {a : ℝ} (ha : a ≠ 0) (x : V) :
    extended u a x = 0 ↔ BranchChart.q (model u (a^2*ν x)) (arcAt u a x) =
      reflect (arcAt u a x) := by
  simp only [funext_iff,extended,ite_eq_right ha,Pi.zero_apply,numeratorAt,
    div_eq_zero_iff,or_iff_left (pow_ne_zero _ ha),sub_eq_zero]

end TriOctagon.ABC
