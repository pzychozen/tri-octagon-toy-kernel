module

public import TriOctagon.ExteriorField

/-!
# GM01 E3–E5. Conditional all-space construction

The only analytic interface is the scalar Newton inverse on smooth compact
test functions. No magnetic equation is assumed. The exterior results in
ExteriorField and CurrentPotential do not use this interface.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.FrozenFields

open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw
open scoped ContDiff

def cloud (f : Scalar) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f
def N (f : Scalar) (x : V) : ℝ := ∫ u, f u * RadialMean.K (x-u)

/-- Required properties of the scalar free-space Green operator. -/
structure ScalarInverse : Prop where
  existsIntegral : ∀ f, cloud f → ∀ x, Integrable (fun u => f u * RadialMean.K (x-u))
  smooth : ∀ f, cloud f → ContDiff ℝ ∞ (N f)
  scalar : ∀ f, cloud f → ∀ x, lap (N f) x = -(4*Real.pi)*f x
  derivative : ∀ f, cloud f → ∀ i, d i (N f) = N (d i f)

def phi (G : ℝ) (ρ : Scalar) (x : V) := -G*N ρ x
def A (C : ℝ) (M : Vector) (x : V) : V := fun i => C*N (comp (curl M) i) x
def B (C : ℝ) (M : Vector) := curl (A C M)

theorem d_smooth {f : Scalar} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (d i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem d_cloud {f : Scalar} (h : cloud f) (i : Fin 3) : cloud (d i f) :=
  ⟨d_smooth h.1 i,h.2.fderiv_apply ℝ _⟩

theorem d_sub {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : V) :
    d i (fun y => f y - g y) x = d i f x - d i g x := by
  rw [d,fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem d_add {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) (x : V) :
    d i (fun y => f y + g y) x = d i f x + d i g x := by
  rw [d,fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem scale {f : Scalar} (hf : ContDiff ℝ ∞ f) (t : ℝ) (i : Fin 3) :
    d i (fun y => t*f y) = fun x => t*d i f x :=
  funext fun x => ExteriorField.d_scale (hf.differentiable (by simp) x) t i

theorem scale_lap {f : Scalar} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : V) :
    lap (fun y => c*f y) x = c*lap f x := by
  simp only [lap,scale hf,scale (d_smooth hf _),mul_add]

theorem gravity (h : ScalarInverse) {ρ : Scalar} (hρ : cloud ρ) (G : ℝ) (x : V) :
    lap (phi G ρ) x = 4*Real.pi*G*ρ x := by
  unfold phi
  rw [scale_lap (h.smooth _ hρ),h.scalar _ hρ]
  ring

variable {M : Vector}

theorem curl_comp (M : Vector) (i : Fin 3) :
    comp (curl M) i = fun x => d (i+1) (comp M (i+2)) x - d (i+2) (comp M (i+1)) x :=
  funext fun x => CurrentPotential.cyclic M x i

theorem curl_cloud (hm : ∀ i, cloud (comp M i)) (i : Fin 3) : cloud (comp (curl M) i) := by
  rw [curl_comp]
  exact ⟨(d_smooth (hm _).1 _).sub (d_smooth (hm _).1 _),
    (d_cloud (hm _) _).2.sub (d_cloud (hm _) _).2⟩

theorem curl_curl (hm : ∀ i, ContDiff ℝ ∞ (comp M i)) (x : V) (i : Fin 3) :
    curl (curl M) x i = d i (BoundCurrent.div M) x - lap (comp M i) x := by
  rw [CurrentPotential.cyclic,curl_comp,curl_comp]
  have hp (i j : Fin 3) := d_smooth (hm j) i
  unfold BoundCurrent.div lap
  have h : ContDiff ℝ ∞ (fun y => d 0 (comp M 0) y + d 1 (comp M 1) y) :=
    (hp 0 0).add (hp 1 1)
  rw [d_sub (hp _ _) (hp _ _),d_sub (hp _ _) (hp _ _),
    d_add h (hp _ _),d_add (hp _ _) (hp _ _),
    BoundCurrent.mixed (hm _) (i+1) (i+2+1),BoundCurrent.mixed (hm _) (i+2) (i+1+2)]
  fin_cases i <;> norm_num [Fin.add_def] <;> ring

theorem A_comp (C : ℝ) (M : Vector) (i : Fin 3) :
    comp (A C M) i = fun x => C*N (comp (curl M) i) x := rfl

theorem potential_smooth (h : ScalarInverse) (hm : ∀ i, cloud (comp M i)) (C : ℝ)
    (i : Fin 3) : ContDiff ℝ ∞ (comp (A C M) i) := by
  rw [A_comp]
  exact contDiff_const.mul (h.smooth _ (curl_cloud hm i))

theorem vector_poisson (h : ScalarInverse) (hm : ∀ i, cloud (comp M i))
    (C : ℝ) (x : V) (i : Fin 3) :
    -lap (comp (A C M) i) x = (4*Real.pi*C)*curl M x i := by
  rw [A_comp,scale_lap (h.smooth _ (curl_cloud hm i)),h.scalar _ (curl_cloud hm i),comp]
  ring

theorem coulomb (h : ScalarInverse) (hm : ∀ i, cloud (comp M i)) (C : ℝ) :
    BoundCurrent.div (A C M) = fun _ => 0 := by
  funext x
  have hs (i : Fin 3) : d i (comp (A C M) i) x = C*N (d i (comp (curl M) i)) x := by
    rw [A_comp,scale (h.smooth _ (curl_cloud hm i)),h.derivative _ (curl_cloud hm i)]
  rw [BoundCurrent.div,hs,hs,hs,← mul_add,← mul_add]
  have hi (i : Fin 3) := h.existsIntegral _ (d_cloud (curl_cloud hm i) i) x
  unfold N
  have hi' : Integrable (fun u =>
      d 0 (comp (curl M) 0) u * RadialMean.K (x-u) +
      d 1 (comp (curl M) 1) u * RadialMean.K (x-u)) := (hi 0).add (hi 1)
  rw [← integral_add (hi 0) (hi 1),← integral_add hi' (hi 2)]
  have he (u : V) := BoundCurrent.continuity (M := M) (fun i => (hm i).1) u
  unfold BoundCurrent.div at he
  simp_rw [← add_mul,he,zero_mul,integral_zero,mul_zero]

theorem gauss (h : ScalarInverse) (hm : ∀ i, cloud (comp M i)) (C : ℝ) (x : V) :
    BoundCurrent.div (B C M) x = 0 :=
  BoundCurrent.continuity (potential_smooth h hm C) x

theorem ampere (h : ScalarInverse) (hm : ∀ i, cloud (comp M i)) (C : ℝ) (x : V) :
    curl (B C M) x = (4*Real.pi*C) • curl M x := by
  funext i
  rw [B,curl_curl (potential_smooth h hm C),coulomb h hm C]
  have hz : d i (fun _ : V => 0) x = 0 := by simp [d]
  rw [hz,zero_sub,vector_poisson h hm]
  rfl

theorem no_free_current (h : ScalarInverse) (hm : ∀ i, cloud (comp M i))
    {C : ℝ} (hC : 4*Real.pi*C ≠ 0) (x : V) :
    curl (fun y => (4*Real.pi*C)⁻¹ • B C M y - M y) x = 0 := by
  let μ := 4*Real.pi*C
  have hb (i : Fin 3) : ContDiff ℝ ∞ (comp (B C M) i) := by
    rw [B,curl_comp]
    exact (d_smooth (potential_smooth h hm C _) _).sub (d_smooth (potential_smooth h hm C _) _)
  have ht (i j : Fin 3) : d i (comp (fun y => μ⁻¹ • B C M y - M y) j) x =
      μ⁻¹*d i (comp (B C M) j) x - d i (comp M j) x := by
    have he : comp (fun y => μ⁻¹ • B C M y - M y) j =
        fun y => μ⁻¹*comp (B C M) j y - comp M j y := rfl
    rw [he,d_sub (contDiff_const.mul (hb j)) (hm j).1,scale (hb j)]
  funext i
  have he := congrFun (ampere h hm C x) i
  rw [CurrentPotential.cyclic,Pi.smul_apply,smul_eq_mul,CurrentPotential.cyclic] at he
  rw [CurrentPotential.cyclic,ht,ht,Pi.zero_apply]
  have hc : C ≠ 0 := right_ne_zero_of_mul hC
  dsimp [μ]
  field_simp
  linear_combination he

theorem radial (P : PosedSource.Profile) (b : V) (G m C : ℝ) :
    phi G (fun u => m*P.value u) = CurrentPotential.phi P G m ∧
    A C (CurrentPotential.magnet P b) = CurrentPotential.potential P C b ∧
    B C (CurrentPotential.magnet P b) = curl (CurrentPotential.potential P C b) :=
  ⟨rfl,rfl,rfl⟩

theorem far : Tendsto magnitude (cocompact V) atTop := by
  apply tendsto_atTop_mono _ tendsto_norm_cocompact_atTop
  intro z
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact RadialSource.coord z i

theorem gravity_decay (P : PosedSource.Profile) (G m : ℝ) :
    Tendsto (CurrentPotential.phi P G m) (cocompact V) (𝓝 0) := by
  apply (far.const_div_atTop (-G*m)).congr'
  filter_upwards [far.eventually (eventually_gt_atTop P.radius)] with x hx
  rw [CurrentPotential.scalar P G m hx,RadialMean.K]
  ring

theorem magnetic_decay (P : PosedSource.Profile) (C : ℝ) (b : V) :
    Tendsto (curl (CurrentPotential.potential P C b)) (cocompact V) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨D,hD⟩ := RadialPair.hess_bound (axis i) b 1 (by norm_num)
  have ht : Tendsto (fun x => magnitude x ^ 3) (cocompact V) atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp far
  rw [Pi.zero_apply,tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop (|C| * D)) (Eventually.of_forall fun x => norm_nonneg _) ?_
  filter_upwards [far.eventually (eventually_gt_atTop P.radius)] with x hx
  have hp := P.positive.trans hx
  have hn : magnitude (Forces.unit x) = 1 := by
    rw [magnitude,NewtonKernel.unit_sq hp,Real.sqrt_one]
  have he : NewtonKernel.hess x (axis i) b =
      NewtonKernel.hess (Forces.unit x) (axis i) b / magnitude x ^ 3 := by
    simp only [NewtonKernel.hess,NewtonKernel.invR,hn,one_pow,div_one]
    simp only [Forces.unit,Forces.dot_scale]
    field_simp
  rw [Real.norm_eq_abs,ExteriorField.field_b P C b hx,he,abs_mul,abs_div,
    abs_of_pos (pow_pos hp 3),← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hD _ hn.ge) (abs_nonneg _)) (by positivity)

theorem radial_laws (h : ScalarInverse) (P : PosedSource.Profile) (G m C : ℝ)
    (hC : 4*Real.pi*C ≠ 0) (b : V) (x : V) :
    lap (CurrentPotential.phi P G m) x = 4*Real.pi*G*(m*P.value x) ∧
    BoundCurrent.div (curl (CurrentPotential.potential P C b)) x = 0 ∧
    curl (fun y => (4*Real.pi*C)⁻¹ • curl (CurrentPotential.potential P C b) y -
      CurrentPotential.magnet P b y) x = 0 := by
  have hc := RadialSource.support P.positive (RadialSource.outside P)
  have hr : cloud (fun u => m*P.value u) :=
    ⟨contDiff_const.mul P.smooth,HasCompactSupport.mul_left hc⟩
  have hm (i : Fin 3) : cloud (comp (CurrentPotential.magnet P b) i) :=
    ⟨P.smooth.mul contDiff_const,HasCompactSupport.mul_right hc⟩
  exact ⟨gravity h hr G x,gauss h hm C x,no_free_current h hm hC x⟩

/-- The radial pair reduction also follows directly by sampling the
external body at every source point of the first body. -/
theorem field_energy (P Q : PosedSource.Profile) (G C : ℝ) (a b : Source) {z : V}
    (hz : P.radius + Q.radius < magnitude z) :
    (∫ u, P.value u * (a.1 * CurrentPotential.phi Q G b.1 (z+u) -
      dot a.2 (curl (CurrentPotential.potential Q C b.2) (z+u)))) =
    energy G C (magnitude z) (Forces.unit z) a b := by
  refine Eq.trans ?_ ((CrossEnergy.exterior_energy P G C a b
    (show P.radius < magnitude z by linarith [Q.positive])).trans (Forces.pair_energy G C a b z))
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : P.radius < magnitude u
  · simp only [RadialSource.outside P u hu,zero_mul]
  have hx : Q.radius < magnitude (z+u) := by linarith [RadialSource.within_ball z u]
  rw [CurrentPotential.scalar Q G b.1 hx,ExteriorField.dipole Q C b.2 hx,
    Forces.potential,Forces.external_energy,RadialMean.K]
  ring

end TriOctagon.FrozenFields
