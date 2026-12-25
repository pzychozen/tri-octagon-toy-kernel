module

public import TriOctagon.Dipole

/-!
# GM04. The potential form of the source disk identity

Differentiate the integrated Newton potential in the direction z × q.
The scalar triple product identifies this with the q projection of
the gradient crossed with the source normal.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SourcePotential

open CircleWire Stores Real Set MomentLaw NewtonKernel MeasureTheory Topology
open scoped Interval

def Φ (p : V) (a : ℝ) := Green.disk a (fun r θ => 1/magnitude (loc p r θ))

private theorem good {a : ℝ} {f : Green.Polar} (hc : ∀ r ∈ [[0,a]], ∀ θ,
    ContinuousAt (Function.uncurry f) (r,θ)) : DiskSource.Good a f := by
  constructor
  · intro r hr
    have ht : r ∈ [[0,a]] := Icc_subset_uIcc hr
    exact Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr
      fun θ => (hc r ht θ).comp (continuousAt_const.prodMk_nhds continuousAt_id)) _ _
  · have hp : ContinuousOn (fun x : ℝ × ℝ => x.1 * f x.1 x.2)
        ([[0,a]] ×ˢ [[0,2*π]]) := fun x hx =>
      (continuousAt_fst.mul (hc x.1 hx.1 x.2)).continuousWithinAt
    have hi := (hp.integrableOn_compact (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at hi
    rw [intervalIntegrable_iff,IntegrableOn]
    apply hi.integral_prod_left.congr
    refine Filter.Eventually.of_forall fun r => ?_
    simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
      uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π),integral_const_mul]

theorem derivative {p : V} {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hs : ∀ r ∈ [[0,a]], ∀ θ, δ ≤ magnitude (loc p r θ)) (v : V) :
    HasDerivAt (fun t : ℝ => Φ (p+t • v) a)
      (Green.disk a (fun r θ => grad (loc p r θ) v)) 0 := by
  let S := {t : ℝ | |t| * magnitude v < δ/2}
  have ho : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have h₀ : S ∈ 𝓝 (0:ℝ) := ho.mem_nhds (by simp [S,hd])
  have hp (t) (ht : t ∈ S) (r) (hr : r ∈ [[0,a]]) (θ) :
      δ/2 ≤ magnitude (loc (p+t • v) r θ) := by
    have hq := hs r hr θ
    have hu := unit_sq (hd.trans_le hq)
    let n := Forces.unit (loc p r θ)
    have he : dot n (loc p r θ) = magnitude (loc p r θ) := by
      have hn := hd.trans_le hq
      unfold n Forces.unit
      rw [Forces.dot_scale,show dot (loc p r θ) (loc p r θ) = magnitude (loc p r θ)^2
        from (sq_sqrt (KernBound.positive _)).symm]
      field_simp
    have hl : |t * dot n v| < δ/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (project hu v) (abs_nonneg t)).trans_lt ht
    apply le_trans _ (Translation.vertical hu)
    change _ ≤ dot n _
    rw [show dot n (loc (p+t • v) r θ) = dot n (loc p r θ) + t*dot n v by
      simp only [loc,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring,he]
    linarith [(abs_lt.mp hl).1]
  have hm : 0 < δ/2 := by linarith
  let F := fun (t r θ : ℝ) => 1/magnitude (loc (p+t • v) r θ)
  let G := fun (t r θ : ℝ) => grad (loc (p+t • v) r θ) v
  have hd' := DiskSource.disk_rate (F := F) (G := G) (C := magnitude v/(δ/2)^2)
    h₀ ho ha (by
      intro t ht
      refine good (fun r hr θ => ?_)
      have hne := (hm.trans_le (hp t ht r hr θ)).ne'
      refine ContinuousAt.div continuousAt_const ?_ hne
      unfold magnitude loc E dot
      fun_prop) (by
      intro t ht
      refine good (fun r hr θ => ?_)
      have hne := (hm.trans_le (hp t ht r hr θ)).ne'
      refine ContinuousAt.mul ?_ (ContinuousAt.div continuousAt_const ?_ (pow_ne_zero 3 hne))
      all_goals simp only [magnitude,loc,E,dot]; fun_prop) (by
      intro t ht r hr θ _
      have hq := hp t ht r (Icc_subset_uIcc hr) θ
      let X := loc (p+t • v) r θ
      have hn : 0 < magnitude X := hm.trans_le hq
      change |grad X v| ≤ _
      rw [show grad X v = -dot (Forces.unit X) v/magnitude X^2 by
        rw [grad,invR,Forces.unit,Forces.dot_scale]; field_simp,
        abs_div,abs_neg,abs_of_pos (pow_pos hn 2)]
      exact div_le_div₀ (sqrt_nonneg _) (project (unit_sq hn) v)
        (by positivity) (pow_le_pow_left₀ hm.le hq _)) (by
      intro t ht r hr θ _
      have hx : HasDerivAt (fun s : ℝ => loc (p+s • v) r θ) v t := by
        simpa [loc] using (((hasDerivAt_id' t).smul_const v).const_add p).add_const (r • (-E θ))
      exact newton_rate hx (hm.trans_le (hp t ht r (Icc_subset_uIcc hr) θ)))
  simpa [Φ,F,G] using hd'

theorem identity {p : V} {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hs : ∀ r ∈ [[0,a]], ∀ θ, δ ≤ magnitude (loc p r θ)) (g j : ℝ) (q : V) :
    potential g j a p q = factor g j *
      deriv (fun t : ℝ => Φ (p+t • Forces.cross z q) a) 0 := by
  rw [(derivative ha hd hs _).deriv,CurlDisk.potential_disk ha (fun r hr θ =>
    hd.trans_le (hs r hr θ))]

end TriOctagon.SourcePotential
