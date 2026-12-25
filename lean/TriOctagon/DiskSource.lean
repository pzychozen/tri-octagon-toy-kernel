module

public import TriOctagon.DiskAverage
public import TriOctagon.NewtonKernel
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# GM06 C05. Differentiation through a filled source disk

This representation starts at the Hessian disk formula of GM04.
Both the observation direction and the source normal have Euclidean
length one. The clearance applies to the whole source disk.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.DiskSource

open Green MeasureTheory Real Set Filter Topology Stores NewtonKernel MomentLaw

structure Good (a : ℝ) (F : Polar) : Prop where
  row : ∀ r ∈ Icc 0 a, IntervalIntegrable (F r) volume 0 (2*π)
  radial : IntervalIntegrable (fun r => r * (∫ θ in (0:ℝ)..2*π, F r θ)) volume 0 a

theorem row_size {g : ℝ → ℝ} {C : ℝ}
    (hi : IntervalIntegrable g volume 0 (2*π))
    (hb : ∀ θ ∈ Icc 0 (2*π), |g θ| ≤ C) :
    |∫ θ in (0:ℝ)..2*π, g θ| ≤ 2*π*C := by
  have hp : (0:ℝ) ≤ 2*π := by positivity
  have hz := (intervalIntegral.abs_integral_le_integral_abs hp).trans
    (intervalIntegral.integral_mono_on hp hi.abs intervalIntegrable_const hb)
  simpa using hz

theorem size {a C : ℝ} {F : Polar} (ha : 0 < a) (h : Good a F)
    (hb : ∀ r ∈ Icc 0 a, ∀ θ ∈ Icc 0 (2*π), |F r θ| ≤ C) :
    |disk a F| ≤ π*a^2*C := by
  have hd (t : ℝ) : HasDerivAt (fun s => π*s^2*C) (t*(2*π*C)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul π).mul_const C using 1
    norm_num
    ring
  have hi : IntervalIntegrable (fun t => t*(2*π*C)) volume 0 a :=
    (by fun_prop : Continuous (fun t : ℝ => t*(2*π*C))).intervalIntegrable _ _
  have hz := (intervalIntegral.abs_integral_le_integral_abs ha.le).trans
    (intervalIntegral.integral_mono_on ha.le h.radial.abs hi (fun r hr => by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_left (row_size (h.row r hr) (hb r hr)) hr.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi] at hz
  simpa [disk] using hz

theorem under {t ℓ : ℝ} {F G : ℝ → ℝ → ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (ht : S ∈ 𝓝 t) (hℓ : 0 ≤ ℓ)
    (hF : ∀ u ∈ S, IntervalIntegrable (F u) volume 0 ℓ)
    (hG : IntervalIntegrable (G t) volume 0 ℓ)
    (hi : IntervalIntegrable f volume 0 ℓ)
    (hb : ∀ r ∈ Icc 0 ℓ, ∀ u ∈ S, |G u r| ≤ f r)
    (hd : ∀ r ∈ Icc 0 ℓ, ∀ u ∈ S, HasDerivAt (fun s => F s r) (G u r) u) :
    HasDerivAt (fun u => ∫ r in (0:ℝ)..ℓ, F u r) (∫ r in (0:ℝ)..ℓ, G t r) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) ht ?_ (hF t (mem_of_mem_nhds ht)) hG.def'.aestronglyMeasurable
    ?_ hi ?_).2
  · filter_upwards [ht] with u hu using (hF u hu).def'.aestronglyMeasurable
  · filter_upwards with r hr
    rw [uIoc_of_le hℓ] at hr
    simpa [Real.norm_eq_abs] using hb r (Ioc_subset_Icc_self hr)
  · filter_upwards with r hr
    rw [uIoc_of_le hℓ] at hr
    exact hd r (Ioc_subset_Icc_self hr)

theorem disk_rate {a C t : ℝ} {F G : ℝ → Polar} {S : Set ℝ}
    (ht : S ∈ 𝓝 t) (ho : IsOpen S) (ha : 0 < a)
    (hF : ∀ u ∈ S, Good a (F u)) (hG : ∀ u ∈ S, Good a (G u))
    (hb : ∀ u ∈ S, ∀ r ∈ Icc 0 a, ∀ θ ∈ Icc 0 (2*π), |G u r θ| ≤ C)
    (hd : ∀ u ∈ S, ∀ r ∈ Icc 0 a, ∀ θ ∈ Icc 0 (2*π),
      HasDerivAt (fun s => F s r θ) (G u r θ) u) :
    HasDerivAt (fun s => disk a (F s)) (disk a (G t)) t := by
  have hp : (0:ℝ) ≤ 2*π := by positivity
  refine under (F := fun u r => r*(∫ θ in (0:ℝ)..2*π, F u r θ))
    (G := fun u r => r*(∫ θ in (0:ℝ)..2*π, G u r θ))
    (f := fun r => r*(2*π*C)) ht ha.le (fun u hu => (hF u hu).radial)
    (hG t (mem_of_mem_nhds ht)).radial ((by fun_prop : Continuous (fun r => r*(2*π*C))).intervalIntegrable _ _) ?_ ?_
  · intro r hr u hu
    rw [abs_mul,abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (row_size ((hG u hu).row r hr) (hb u hu r hr)) hr.1
  · intro r hr u hu
    exact (under (F := fun z => F z r) (G := fun z => G z r) (f := fun _ => C)
      (ho.mem_nhds hu) hp (fun z hz => (hF z hz).row r hr)
      ((hG u hu).row r hr) intervalIntegrable_const
      (fun θ hθ z hz => hb z hz r hr θ hθ) (fun θ hθ z hz => hd z hz r hr θ hθ)).const_mul r

/-- A source disk moving relative to a straight receiver ray. The two
angular variables in the disk integral belong to the source chart. -/
structure Path where
  start : ℝ → ℝ → V
  v : V
  normal : V
  test : V
  speed : dot v v = 1
  unit₁ : dot normal normal = 1
  unit₂ : dot test test = 1

def loc (p : Path) (t r θ : ℝ) := p.start r θ + t • p.v
def kernel (p : Path) (t r θ : ℝ) := hess (loc p t r θ) p.normal p.test
def slope (p : Path) (t r θ : ℝ) := first (loc p t r θ) p.v p.normal p.test
def curve (p : Path) (t r θ : ℝ) :=
  KernBound.form (Forces.unit (loc p t r θ)) p.v p.normal p.test / magnitude (loc p t r θ)^5

structure Domain (p : Path) (a : ℝ) (U : Set ℝ) (d : ℝ) : Prop where
  positive : 0 < d
  regular : IsOpen U
  away : ∀ u ∈ U, ∀ r ∈ Icc 0 a, ∀ θ ∈ Icc 0 (2*π), d ≤ magnitude (loc p u r θ)
  values : ∀ u ∈ U, Good a (kernel p u)
  slopes : ∀ u ∈ U, Good a (slope p u)
  curves : ∀ u ∈ U, Good a (curve p u)

variable {p : Path} {a d t δ : ℝ} {U : Set ℝ}

theorem curve_size (hd : 0 < δ) {r θ : ℝ} (hl : δ ≤ magnitude (loc p t r θ)) :
    |curve p t r θ| ≤ 24/δ^5 := by
  have hn := unit_sq (hd.trans_le hl)
  rw [curve,abs_div,abs_of_pos (pow_pos (hd.trans_le hl) 5)]
  have hb := KernBound.bilinear hn p.unit₁ p.unit₂ p.v
  rw [p.speed,mul_one] at hb
  exact div_le_div₀ (by norm_num) hb (by positivity) (pow_le_pow_left₀ hd.le hl _)

theorem disk_derivatives (ha : 0 < a) (h : Domain p a U d) (ht : t ∈ U) :
    HasDerivAt (fun s => disk a (kernel p s)) (disk a (slope p t)) t ∧
    HasDerivAt (fun s => disk a (slope p s)) (disk a (curve p t)) t := by
  have hd (u r θ : ℝ) : HasDerivAt (fun s => loc p s r θ) p.v u := by
    simpa [loc] using ((hasDerivAt_id' u).smul_const p.v).const_add (p.start r θ)
  have hp := h.positive
  constructor
  · refine disk_rate (C := 24/d^4) (h.regular.mem_nhds ht) h.regular ha h.values h.slopes ?_ ?_
    · intro u hu r hr θ hθ
      have hb := h.away u hu r hr θ hθ
      have he := first_bound (hp.trans_le hb) p.unit₁ p.unit₂ p.v
      rw [show magnitude p.v = 1 by simp [magnitude,p.speed],mul_one] at he
      exact he.trans (div_le_div₀ (by norm_num) le_rfl (by positivity)
        (pow_le_pow_left₀ hp.le hb _))
    · exact fun u hu r hr θ hθ => first_rate _ _ (hd u r θ)
        (hp.trans_le (h.away u hu r hr θ hθ))
  · refine disk_rate (C := 24/d^5) (h.regular.mem_nhds ht) h.regular ha h.slopes h.curves ?_ ?_
    · exact fun u hu r hr θ hθ => curve_size hp (h.away u hu r hr θ hθ)
    · exact fun u hu r hr θ hθ => second_rate _ _ (hd u r θ)
        (hp.trans_le (h.away u hu r hr θ hθ))

theorem disk_curvature (ha : 0 < a) (h : Domain p a U d) (ht : t ∈ U)
    (hδ : 0 < δ) (hs : ∀ r ∈ Icc 0 a, ∀ θ ∈ Icc 0 (2*π), δ ≤ magnitude (loc p t r θ))
    (g j : ℝ) (hg : 0 < g) :
    |g*j/(4*π) * disk a (curve p t)| ≤ 6*g*a^2*|j|/δ^5 := by
  have he := size ha (h.curves t ht) (fun r hr θ hθ => curve_size hδ (hs r hr θ hθ))
  rw [abs_mul,abs_div,abs_mul,abs_of_pos hg,abs_of_pos (by positivity : 0 < 4*π)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp; ring)

end TriOctagon.DiskSource
