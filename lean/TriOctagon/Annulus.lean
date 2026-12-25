module

public import TriOctagon.Embedding
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

/-! Global annulus coordinates for exactly the embedded shell. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Shell

def horizontalPart (x : Point) : ℂ := ⟨x.1,x.2.1-Real.sqrt 3/6⟩
def place (u : ℂ) (z : ℝ) : Point := (u.re,u.im+Real.sqrt 3/6,z)

theorem horizontal_place (u : ℂ) (z : ℝ) : horizontalPart (place u z) = u := by
  apply Complex.ext <;> simp [place,horizontalPart]

theorem place_horizontal (x : Point) : place (horizontalPart x) x.2.2 = x := by
  simp [place,horizontalPart]

/-- Radial gauge of the equilateral triangle, relative to the centroid. -/
def gauge (u : ℂ) : ℝ :=
  max (-3*u.re+Real.sqrt 3*u.im) (max (-2*Real.sqrt 3*u.im) (3*u.re+Real.sqrt 3*u.im))

theorem gauge_floor (x : Point) :
    gauge (horizontalPart x) = 1 - 3 * floorCoord x := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [floorCoord, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3),
    ← max_sub_sub_left, ← max_sub_sub_left]
  unfold gauge
  congr 1
  · norm_num [horizontalPart, bary]
    linear_combination -h/6
  · congr 1
    · norm_num [horizontalPart,bary]
      linear_combination h/3
    · norm_num [horizontalPart,bary]
      linear_combination -h/6

theorem gauge_pos {u : ℂ} (hu : u ≠ 0) : 0 < gauge u := by
  by_contra! h
  rw [gauge,max_le_iff,max_le_iff] at h
  apply hu
  have hy : Real.sqrt 3 * u.im = 0 := by linarith
  exact Complex.ext (by simp; linarith) ((mul_eq_zero.mp hy).resolve_left (by positivity))

theorem gauge_scale (u : ℂ) {a : ℝ} (ha : 0 ≤ a) : gauge (a • u) = a * gauge u := by
  rw [gauge, gauge, mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  congr 1
  · ring
  · congr 1 <;> ring

def foot (w : Circle) : ℂ := (gauge (w:ℂ))⁻¹ • (w:ℂ)
def height (w : Circle) := roof (place (foot w) 0)

theorem foot_gauge (w : Circle) : gauge (foot w) = 1 := by
  have h := gauge_pos w.coe_ne_zero
  rw [foot, gauge_scale _ (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

theorem foot_plane (w : Circle) (z : ℝ) : floorCoord (place (foot w) z) = 0 := by
  have h := gauge_floor (place (foot w) z)
  rw [horizontal_place, foot_gauge] at h
  linarith

theorem height_pos (w : Circle) : 0 < height w := roof_positive _ (foot_plane w 0)

theorem foot_inj : Function.Injective foot := by
  intro u v h
  have hu := gauge_pos u.coe_ne_zero
  have hv := gauge_pos v.coe_ne_zero
  have he := congrArg norm h
  simp only [foot,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),
    abs_of_pos (inv_pos.mpr hv),Circle.norm_coe,mul_one] at he
  unfold foot at h
  rw [he] at h
  exact Subtype.ext (smul_right_injective _ (inv_ne_zero hv.ne') h)

theorem foot_surj {u : ℂ} (h : gauge u = 1) : ∃ w, foot w = u := by
  have hu : u ≠ 0 := by
    rintro rfl
    norm_num [gauge] at h
  have hn := norm_pos_iff.mpr hu
  have he : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  refine ⟨⟨‖u‖⁻¹ • u, ?_⟩,?_⟩
  · exact mem_sphere_zero_iff_norm.mpr he
  · change (gauge (‖u‖⁻¹ • u))⁻¹ • (‖u‖⁻¹ • u) = u
    rw [gauge_scale _ (inv_nonneg.mpr hn.le),h,mul_one,inv_inv,smul_smul,
      mul_inv_cancel₀ hn.ne',one_smul]

abbrev Cylinder := Circle × Set.Icc (-1 : ℝ) 1

def cylinderMap (a : Cylinder) : ↥surface :=
  ⟨place (foot a.1) (a.2.val * height a.1), by
    rw [surface_spec]
    refine ⟨foot_plane _ _,?_⟩
    change |a.2.val * height a.1| ≤ height a.1
    rw [abs_mul, abs_of_pos (height_pos a.1)]
    exact mul_le_of_le_one_left (height_pos a.1).le (abs_le.mpr a.2.property)⟩

theorem cylinder_injective : Function.Injective cylinderMap := by
  rintro ⟨u,r⟩ ⟨v,s⟩ h
  have he := congrArg (fun p : ↥surface => horizontalPart p.val) h
  simp only [cylinderMap, horizontal_place] at he
  obtain rfl := foot_inj he
  have hh : r.val * height u = s.val * height u := congrArg (fun p : ↥surface => p.val.2.2) h
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (height_pos u).ne' hh))

theorem cylinder_surjective : Function.Surjective cylinderMap := by
  rintro ⟨x,hx⟩
  obtain ⟨hf,hz⟩ := (surface_spec x).mp hx
  obtain ⟨w,hw⟩ := foot_surj (u:=horizontalPart x) (by rw [gauge_floor,hf]; ring)
  have hs : height w = roof x := by
    rw [height,hw]
    simp [roof,topCoord,bary,place,horizontalPart]
  have hp := roof_positive x hf
  have hi : x.2.2 / roof x ∈ Set.Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact hz
  refine ⟨(w,⟨_,hi⟩), Subtype.ext ?_⟩
  change place (foot w) (x.2.2 / roof x * height w) = x
  rw [hs, hw, div_mul_cancel₀ _ hp.ne', place_horizontal]

theorem cylinder_continuous : Continuous cylinderMap := by
  have hg : Continuous gauge := by unfold gauge; fun_prop
  have hf : Continuous foot := by
    unfold foot
    exact ((hg.comp continuous_subtypeVal).inv₀
      (fun w : Circle => (gauge_pos w.coe_ne_zero).ne')).smul continuous_subtypeVal
  have hh : Continuous height := by
    unfold height roof topCoord
    norm_num [bary,place]
    fun_prop
  apply Continuous.subtype_mk
  unfold place
  fun_prop

/-- A global homeomorphism for the actual subset of real coordinate space. -/
def annulus : Cylinder ≃ₜ ↥surface :=
  Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective cylinderMap ⟨cylinder_injective, cylinder_surjective⟩)
    cylinder_continuous

theorem surface_compact : IsCompact surface := isCompact_iff_compactSpace.mpr annulus.compactSpace

theorem surface_connected : IsConnected surface := by
  let : ConnectedSpace (Set.Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  exact isConnected_iff_connectedSpace.mpr (cylinder_surjective.connectedSpace cylinder_continuous)

theorem rim_iff (a : Cylinder) :
    |(annulus a).val.2.2| = roof (annulus a).val ↔ |a.2.val| = 1 := by
  change |a.2.val * height a.1| = height a.1 ↔ _
  rw [abs_mul, abs_of_pos (height_pos a.1)]
  exact ⟨fun h => mul_right_cancel₀ (height_pos a.1).ne' (h.trans (one_mul _).symm),
    fun h => by rw [h,one_mul]⟩

end TriOctagon.Shell
