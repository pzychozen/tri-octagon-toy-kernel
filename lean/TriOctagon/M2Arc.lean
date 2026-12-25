module

public import TriOctagon.M2Divided
public import TriOctagon.ABCOnset

/-! The signed amplitude path associated with the normalized M2 centre.
This avoids extending the positive square-root chart through a cusp. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open M2Series (Input E2 O3 companion other output coordC)

variable {u : U}

def arcY (u : U) := unscale (m2 u) 3
def arcMu (u : U) (a : ℝ) := a^2 * ν (m2 u)
def arc (u : U) (a : ℝ) : V :=
  ![a^2 * unscale (m2 u) 0, a^2 * unscale (m2 u) 1, a^2 * unscale (m2 u) 2,
    a * (val u FlipJet.q₁ - a^2 * arcY u * val u FlipJet.q₂),
    a * (val u FlipJet.q₂ + a^2 * arcY u * val u FlipJet.q₁)]

def trial (u : U) (a : ℝ) := BranchChart.slice u (arc u a)
def testOutput (u : U) := output u (trial u) (arcMu u)

theorem centre_nu (hu : Host u) : 0 < ν (m2 u) := by
  have he : 0 < val u FlipJet.c := lt_trans (by norm_num) (FlipJet.coefficient_real hu).2.2.1
  rw [jet_scale]
  exact div_pos he (gains hu).1

theorem arc_input (u : U) : Input u FlipJet.w (companion u (arcY u)) (trial u) := by
  constructor
  · intro i
    refine ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => ?_⟩
    have hh := congrFun (half_identity u) i
    change unscale (m2 u) (StripGraph.coord i) = val u (FlipJet.w i)/2 at hh
    rw [← hh]
    simp only [trial,BranchChart.slice,StripGraph.coord,mul_zero,add_zero]
    split_ifs <;> rfl
  · intro i
    refine ⟨fun a => val u (FlipJet.η i) + a^2 * companion u (arcY u) i,
      ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => by ring⟩,?_⟩
    refine Eventually.of_forall fun a => ?_
    change BranchChart.basis u false i *
        (a*(val u FlipJet.q₁-a^2*arcY u*val u FlipJet.q₂)) + BranchChart.basis u true i *
        (a*(val u FlipJet.q₂+a^2*arcY u*val u FlipJet.q₁)) =
        a*(M2Series.mode u i + a^2*companion u (arcY u) i)
    rw [M2Series.mode_repr,companion]
    ring

theorem arc_parameter (u : U) : E2 (arcMu u) 0 (ν (m2 u)) :=
  ⟨_,M2Series.Bound.const 0,Eventually.of_forall fun a => by unfold arcMu; ring⟩

theorem arc_real (hu : Host u) (fx : FlipJet.Mu u u = u) (i : Site) :
    E2 (fun a => (testOutput u a i).re) (u i) (unscale (m2 u) (StripGraph.coord i)) := by
  have H := ((arc_input u).moving hu fx (arc_parameter u) i).1
  rw [M2Series.quadratic_projection hu i] at H
  change E2 _ _ (realPart (m2 u) i)
  rw [half_identity]
  exact H

theorem arc_cubic (hu : Host u) (b : Bool) :
    coordC u FlipJet.w b + (-(val u FlipJet.m₂ / val u FlipJet.m₁) * arcY u * other u b -
      9 * val u FlipJet.m₁ * ν (m2 u) * M2Series.main u b) = -(arcY u * other u b) := by
  have h₁ := congrFun (solved hu) 3
  have h₂ := congrFun (solved hu) 4
  change source u (m2 u) false - gap u * arcY u * val u FlipJet.q₂ -
    slope u * ν (m2 u) * val u FlipJet.q₁ = 0 at h₁
  change source u (m2 u) true + gap u * arcY u * val u FlipJet.q₁ -
    slope u * ν (m2 u) * val u FlipJet.q₂ = 0 at h₂
  rw [m2_source] at h₁ h₂
  unfold gap slope cubicCoord cubicVector at h₁ h₂
  cases b <;> simp only [coordC,other,M2Series.main,Bool.false_eq_true,↓reduceIte]
  · linear_combination h₁
  · linear_combination h₂

theorem arc_imag (hu : Host u) (fx : FlipJet.Mu u u = u) (b : Bool) :
    O3 (fun a => BranchChart.dot (BranchChart.basis u b) (fun i => (testOutput u a i).im))
      (-M2Series.main u b) (-(arcY u * other u b)) := by
  rw [← arc_cubic hu b]
  exact (arc_input u).imag_coord hu fx (arc_parameter u) b

theorem arc_quotient (u : U) (a : ℝ) :
    BranchChart.q (model u (arcMu u a)) (arc u a) = BranchChart.proj u (testOutput u a) := rfl

end TriOctagon.ABC
