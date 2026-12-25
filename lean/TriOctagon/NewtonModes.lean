module

public import TriOctagon.NewtonWave

/-! # Mode identities for compact smooth sources and the magnetic Laplacian. -/

@[expose] public section
noncomputable section
namespace TriOctagon.WindowMode
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields NewtonProof Real Set
open scoped ContDiff

variable {f : Scalar} {M H : Vector} {μ : ℝ}

theorem mode_shift (k : V) (θ : ℝ) (f : Scalar) :
    mode k (θ+π/2+π/2) f = -mode k θ f := by
  simp only [mode,wave,show θ+π/2+π/2=θ+π by ring,← add_assoc,cos_add_pi,mul_neg,integral_neg]

theorem mode_d (hf : cloud f) (k : V) (θ : ℝ) (i : Fin 3) :
    mode k θ (d i f) = -(k i * mode k (θ+π/2) f) := by
  have ht := wave_smooth k θ
  have h : Test f (wave k θ) i :=
    ⟨hf.1.differentiable (by simp),ht.differentiable (by simp),
      compact_mul (d_cloud hf i) ht.continuous, compact_mul hf (d_smooth ht i).continuous,
      support_vanishes (HasCompactSupport.mul_right hf.2) i⟩
  have e := parts h
  have hp : (fun x => f x * d i (wave k θ) x) = fun x => k i * (f x * wave k (θ+π/2) x) := by
    funext x
    rw [wave_d]
    ring
  rw [hp,integral_const_mul] at e
  unfold mode
  rw [e,neg_neg]

theorem mode_curl (hm : ∀ i, cloud (comp M i)) (k : V) (θ : ℝ) (i : Fin 3) :
    mode k θ (comp (curl M) i) =
      -(k (i+1) * mode k (θ+π/2) (comp M (i+2))) +
       k (i+2) * mode k (θ+π/2) (comp M (i+1)) := by
  have h : mode k θ (comp (curl M) i) =
      mode k θ (d (i+1) (comp M (i+2))) - mode k θ (d (i+2) (comp M (i+1))) := by
    simp only [mode,curl_comp,sub_mul]
    exact integral_sub (compact_mul (d_cloud (hm _) _) (wave_smooth k θ).continuous)
      (compact_mul (d_cloud (hm _) _) (wave_smooth k θ).continuous)
  rw [h,mode_d (hm _),mode_d (hm _),sub_neg_eq_add]

def coeff (M : Vector) (k : V) (θ : ℝ) : V := fun i => mode k θ (comp M i)

theorem mode_curl_curl (hm : ∀ i, cloud (comp M i)) (k : V) (θ : ℝ) (i : Fin 3) :
    mode k θ (comp (curl (curl M)) i) =
      dot k k * coeff M k θ i - k i * dot k (coeff M k θ) := by
  rw [mode_curl (curl_cloud hm),mode_curl hm,mode_curl hm]
  simp only [mode_shift,dot,coeff]
  fin_cases i <;> norm_num <;> ring

theorem lap_field (h : Magnetic μ M H) (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (i : Fin 3) : lap (comp H i) = fun x => -μ * comp (curl (curl M)) i x := by
  have he (i : Fin 3) : comp (curl H) i = fun x => μ * comp (curl M) i x :=
    funext fun x => congrFun (h.curl_eq hμ hm x) i
  have hd : BoundCurrent.div H = fun _ => 0 := funext h.div
  funext x
  have ha := curl_curl h.regular x i
  rw [CurrentPotential.cyclic,he,he,scale (curl_cloud hm _).1,scale (curl_cloud hm _).1,
    hd,show d i (fun _ => 0) x = 0 by simp [d]] at ha
  change lap (comp H i) x = -μ * curl (curl M) x i
  rw [CurrentPotential.cyclic]
  linear_combination ha

theorem mode_field (h : Magnetic μ M H) (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (k : V) (θ : ℝ) (i : Fin 3) :
    mode k θ (lap (comp H i)) =
      -μ * (dot k k * coeff M k θ i - k i * dot k (coeff M k θ)) := by
  rw [← mode_curl_curl hm,lap_field h hm hμ]
  simp only [mode,mul_assoc,integral_const_mul]

end TriOctagon.WindowMode
