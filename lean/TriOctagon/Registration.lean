module

public import TriOctagon.CrystalGroup
public import TriOctagon.Embedding

/-! Upper registration and the extra lower-edge contact rule. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CrystalGroup

def host (i : Fin 3) : Shell.Panel := i+1
def alpha (t : ℝ) : ℝ := radius / Real.sqrt (radius^2+t^2)
def delta (t : ℝ) : ℝ := Real.arctan (t/radius)

theorem positive_radius : 0 < radius := by unfold radius; positivity

/-- Scale and horizontal radius of canonical upper tips of height one. -/
theorem upper_parameters {σ r : ℝ} (hz : σ*1 = 1/2) (hr : σ*r = radius) :
    σ = 1/2 ∧ r = 1/Real.sqrt 3 := by
  have hs : σ = 1/2 := by linarith
  refine ⟨hs,?_⟩
  rw [hs] at hr
  have he : r = 2*radius := by linarith
  rw [he,radius]
  field_simp
  nlinarith [Crystal.sqrt_three_sq]

theorem upper_target (t : ℝ) (i : Fin 3) :
    vertex t (apex false i) + Shell.axis = Shell.panel (host i) 0 (1/2) := by
  fin_cases i <;> norm_num [vertex,apex,axisPoint,radial,altitude,host,normal,
    Shell.panel,Shell.axis,radius,Prod.ext_iff] <;>
    constructor <;> nlinarith [Crystal.sqrt_three_sq]

theorem lower_target (t : ℝ) (i : Fin 3) :
    vertex t (apex true i) + Shell.axis = Shell.panel (host i) (-t) (-1/2) := by
  have hc : radius * (t/radius) = t := mul_div_cancel₀ _ positive_radius.ne'
  have he (i : Fin 3) : vertex t (apex true i) =
      (radius*(normal i).1+t*(normal i).2, radius*(normal i).2-t*(normal i).1,-1/2) := by
    simp [vertex,apex,axisPoint,radial,altitude,Crystal.twist,Prod.ext_iff]
    refine ⟨?_,?_,?_⟩
    · linear_combination (normal i).2 * hc
    · linear_combination (normal i).1 * hc
    · ring
  rw [he]
  fin_cases i <;> norm_num [host,normal,Shell.panel,Shell.axis,radius,Prod.ext_iff] <;>
    constructor <;> nlinarith [Crystal.sqrt_three_sq]

theorem lower_on_edge {t : ℝ} (ht : 0 < t) (hu : t ≤ Shell.side/2) (i : Fin 3) :
    vertex t (apex true i) + Shell.axis ∈ Shell.faceSet (host i) ∧
    Shell.distanceSq (vertex t (apex true i) + Shell.axis)
      (Shell.panel (host i) 0 (-1/2)) = t^2 := by
  rw [lower_target]
  refine ⟨⟨-t,-1/2,?_,rfl⟩,?_⟩
  · norm_num [Shell.inOctagon,abs_of_pos ht]
    constructor <;> linarith [Shell.side_bounds.2]
  · rw [Shell.panel_isometry]
    ring

theorem lower_injective (i : Fin 3) :
    Function.Injective (fun t => vertex t (apex true i)) := by
  intro s t he
  have hs := (edge_registration s i).2.1
  dsimp only at he hs
  rw [he] at hs
  exact neg_injective (hs.symm.trans (edge_registration t i).2.1)

theorem alpha_cos (t : ℝ) : alpha t = Real.cos (delta t) := by
  have hr := positive_radius
  have he : Real.sqrt (radius^2+t^2) = radius * Real.sqrt (1+(t/radius)^2) := by
    rw [show radius^2+t^2 = radius^2*(1+(t/radius)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  rw [alpha,he,delta,Real.cos_arctan]
  field_simp

theorem contraction {t : ℝ} (ht : 0 < t) : 0 < alpha t ∧ alpha t < 1 ∧ 0 < delta t := by
  have hr := positive_radius
  have hb : radius < Real.sqrt (radius^2+t^2) := by
    rw [Real.lt_sqrt hr.le]
    nlinarith
  exact ⟨div_pos hr (hr.trans hb),(div_lt_one (hr.trans hb)).mpr hb,
    Real.arctan_pos.mpr (div_pos ht hr)⟩

theorem rebuild_upper (t : ℝ) (p : Crystal.XY) :
    alpha t • rotate (delta t) (Crystal.twist (t/radius) p) = p := by
  have hp : Real.sqrt (1+(t/radius)^2) ^ 2 = 1+(t/radius)^2 := Real.sq_sqrt (by positivity)
  rw [div_pow] at hp
  rw [alpha_cos,delta]
  apply Prod.ext <;> simp [Crystal.twist,rotate,Real.cos_arctan,Real.sin_arctan] <;>
    field_simp
  · linear_combination -p.1 * hp
  · linear_combination -p.2 * hp

end TriOctagon.CrystalGroup
