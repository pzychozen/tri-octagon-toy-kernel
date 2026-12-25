module

public import TriOctagon.ABCParam

/-! ABC §§4–5. Onset in the whole normalized chart, at points whose
three real displacements can be represented in the expression language.
No slaving condition or restriction on the two other coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open M2Series (Input E2 O3 companion other output)

variable {u : U}

def trialAt (u : U) (x : V) (a : ℝ) := BranchChart.slice u (arcAt u a x)
def movedAt (u : U) (x : V) := output u (trialAt u x) (fun a => a^2 * ν x)

theorem full_input (u : U) (x : V) (v : FlipJet.R) (hv : ∀ j, val u (v j) / 2 = realPart x j) :
    Input u v (companion u (unscale x 3)) (trialAt u x) := by
  constructor
  · intro i
    refine ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => ?_⟩
    rw [hv i]
    simp only [trialAt,BranchChart.slice,realPart,StripGraph.coord,mul_zero,add_zero]
    split_ifs <;> rfl
  · intro i
    refine ⟨fun a => val u (FlipJet.η i) + a^2 * companion u (unscale x 3) i,
      ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => by ring⟩,?_⟩
    refine Eventually.of_forall fun a => ?_
    change BranchChart.basis u false i *
        (a*(val u FlipJet.q₁-a^2*unscale x 3*val u FlipJet.q₂)) + BranchChart.basis u true i *
        (a*(val u FlipJet.q₂+a^2*unscale x 3*val u FlipJet.q₁)) =
        a*(M2Series.mode u i + a^2*companion u (unscale x 3) i)
    rw [M2Series.mode_repr,companion]
    ring

theorem full_parameter (x : V) : E2 (fun a => a^2 * ν x) 0 (ν x) :=
  ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => by ring⟩

theorem full_radial (hu : Host u) (fx : FlipJet.Mu u u = u)
    (x : V) (v : FlipJet.R) (hv : ∀ j, val u (v j) / 2 = realPart x j) (i : Site) :
    Tendsto (fun a => ((movedAt u x a i).re - u i - a^2 * unscale x (StripGraph.coord i))/a^2)
      (𝓝[>] 0) (𝓝 (radial u x i)) := by
  have h := (((full_input u x v hv).moving hu fx (full_parameter x) i).1.divide).sub_const
    (realPart x i)
  rw [real_terms u x v hv i,show FlipJet.radialMap u (realPart x) i + val u (FlipJet.B i)/2 -
      realPart x i = radial u x i by unfold radial; ring] at h
  rw [show output u (trialAt u x) (fun a => a^2 * ν x) = movedAt u x from rfl] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  unfold realPart
  field_simp

theorem full_angular (hu : Host u) (fx : FlipJet.Mu u u = u)
    (x : V) (v : FlipJet.R) (hv : ∀ j, val u (v j) / 2 = realPart x j) (b : Bool) :
    Tendsto (fun a => (BranchChart.dot (BranchChart.basis u b)
      (fun i => (movedAt u x a i).im) -
      -(a*(M2Series.main u b + a^2*unscale x 3*other u b)))/a^3)
      (𝓝[>] 0) (𝓝 (source u x b + gap u * unscale x 3 * other u b -
        slope u * ν x * M2Series.main u b)) := by
  have h := ((full_input u x v hv).imag_coord hu fx (full_parameter x) b).divide.add_const
    (unscale x 3 * other u b)
  rw [imag_terms u x v hv b] at h
  have he : source u x b + (-(val u FlipJet.m₂ / val u FlipJet.m₁) * unscale x 3 * other u b -
      9 * val u FlipJet.m₁ * ν x * M2Series.main u b) + unscale x 3 * other u b =
      source u x b + gap u * unscale x 3 * other u b - slope u * ν x * M2Series.main u b := by
    unfold gap slope
    ring
  rw [he] at h
  rw [show output u (trialAt u x) (fun a => a^2 * ν x) = movedAt u x from rfl] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  field_simp
  ring

theorem full_projection (u : U) (a : ℝ) (x : V) (i : I) :
    numeratorAt u (a,x) i = BranchChart.proj u (movedAt u x a) i - reflect (arcAt u a x) i :=
  rfl

theorem full_limit (hu : Host u) (fx : FlipJet.Mu u u = u)
    (x : V) (v : FlipJet.R) (hv : ∀ j, val u (v j) / 2 = realPart x j) (i : I) :
    Tendsto (fun a : ℝ => numeratorAt u (a,x) i / a^(power i))
      (𝓝[>] 0) (𝓝 (limiting u x i)) := by
  simp only [full_projection]
  fin_cases i
  · exact full_radial hu fx x v hv 0
  · have h := full_radial hu fx x v hv 1
    rw [show StripGraph.coord 1 = 1 by decide] at h
    exact h
  · have h := full_radial hu fx x v hv 2
    rw [show StripGraph.coord 2 = 2 by decide] at h
    exact h
  · have h := full_angular hu fx x v hv false
    simp only [M2Series.main,other,Bool.false_eq_true,↓reduceIte,mul_neg,← sub_eq_add_neg] at h
    exact h
  · exact full_angular hu fx x v hv true

end TriOctagon.ABC
