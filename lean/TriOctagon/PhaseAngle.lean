module

public import TriOctagon.PhaseMeasure

/-! The actual leading angular derivative of one native sync in a
finite unsynchronized orbit. No differentiation through a time limit. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real Filter Topology

theorem first_term {f : ℝ → ℝ} {a b c : ℝ} (h : OddJ f a b c) :
    Tendsto (fun t => f t / t) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨r,hr,he⟩ := h
  apply (hr.limit.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
  change t ≠ 0 at hne
  rw [ht]
  field_simp

theorem fifth_term {f : ℝ → ℝ} {a : ℝ} (h : OddJ f 0 0 a) :
    Tendsto (fun t => f t / t^5) (𝓝[≠] 0) (𝓝 a) := by
  obtain ⟨u,⟨r,⟨A,hA⟩,hr⟩,hu⟩ := h
  have hv : Tendsto (fun t => t^2*r t) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => |t|^2 * A)
    · filter_upwards [hA] with t ht
      rw [norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    · simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.pow 2).mul_const A
  have hl : Tendsto (fun t => a+t^2*r t) (𝓝 0) (𝓝 a) := by simpa using hv.const_add a
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht he hne
  change t ≠ 0 at hne
  rw [ht,he]
  field_simp
  ring

def normalized (t n d a b : ℝ) := 1/(1+(-n/d*t^4)^2) * ((-a*d - -n*b)/d^2)

theorem normalized_eq (p : Tri) (φ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hd : measure p (perp φ) ≠ 0) :
    normalized t (measure p (q φ)/t^5) (measure p (perp φ)/t)
      (dM p (q φ)/t^5) (dM p (perp φ)/t) = slopeAt p φ/t^4 := by
  unfold normalized slopeAt
  rw [show -(measure p (q φ)/t^5)/(measure p (perp φ)/t)*t^4 =
    -measure p (q φ)/measure p (perp φ) by field_simp]
  rw [mul_div_assoc]
  congr 1
  field_simp

theorem norm_value (j : J) (ha : j.A ≠ 0) (φ : ℝ) :
    normalized 0 ((j.R-j.X*j.D)*weight φ) (j.A*√3)
      (dK j*weight φ) ((delta j).A*√3) = dκ j * sin (6*φ) := by
  have hs : (√3 : ℝ) ≠ 0 := by positivity
  simp only [normalized,dκ,weight,zero_pow (by decide : 4 ≠ 0),mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,div_one,one_mul]
  field_simp

theorem normalized_limit {n d a b : ℝ → ℝ} {N D A B : ℝ}
    (hn : Tendsto n (𝓝[≠] 0) (𝓝 N)) (hd : Tendsto d (𝓝[≠] 0) (𝓝 D))
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 A)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 B)) (hD : D ≠ 0) :
    Tendsto (fun t => normalized t (n t) (d t) (a t) (b t))
      (𝓝[≠] 0) (𝓝 (normalized 0 N D A B)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (by exact tendsto_id)
  have hq := (((hn.neg.div hd hD).mul (ht.pow 4)).pow 2).const_add 1
  have hv := ((ha.neg.mul hd).sub (hn.neg.mul hb)).div (hd.pow 2) (pow_ne_zero _ hD)
  exact (tendsto_const_nhds.div hq (by positivity)).mul hv

theorem angle_response {f : ℝ → Tri} {φ : ℝ} {j : J} {c : Common}
    (h : Shape f j c φ) (ha : j.A ≠ 0) :
    Tendsto (fun t => deriv (fun r => angle (Native.sync r (f t)) φ) 0 / t^4)
      (𝓝[≠] 0) (𝓝 (dκ j * sin (6*φ))) := by
  obtain ⟨hn,hv,⟨_,_,hd⟩,⟨_,_,hb⟩⟩ := h.project
  have hD : j.A*√3 ≠ 0 := by positivity
  have hl := normalized_limit (fifth_term hn) (first_term hd) (fifth_term hv) (first_term hb) hD
  rw [norm_value _ ha] at hl
  apply hl.congr'
  filter_upwards [(first_term hd).eventually_ne hD,self_mem_nhdsWithin] with t ht he
  change t ≠ 0 at he
  have hp : measure (f t) (perp φ) ≠ 0 := by intro hz; apply ht; rw [hz,zero_div]
  rw [(angle_deriv _ _ hp).deriv]
  exact normalized_eq (f t) φ he hp

theorem native_insertion (g ε φ : ℝ) (n : ℕ) (ha : 1-3*g ≠ 0) :
    Tendsto (fun t => deriv (fun r => angle (Native.sync r (base g ε φ (n+1) t)) φ) 0 / t^4)
      (𝓝[≠] 0) (𝓝 (Ls (T (1-3*g) ε (z (1-3*g) ε n)) * sin (6*φ))) := by
  obtain ⟨c,hc⟩ := shape g ε φ (n+1)
  rw [← (after_amplitude ha ε n).2]
  exact angle_response hc (by rw [(leading _ _ _).2]; exact pow_ne_zero _ ha)

theorem first_step (g ε φ : ℝ) (ha : 1-3*g ≠ 0) :
    Tendsto (fun t => deriv (fun r => angle (Native.step ε g r 1 (seed t φ)) φ) 0 / t^4)
      (𝓝[≠] 0) (𝓝 ((ε*(1-3*g)^2/4 + 47*(1-3*g)^4/32) * sin (6*φ))) := by
  obtain ⟨c,hc⟩ := shape g ε φ 1
  have hl := angle_response hc (by rw [(leading _ _ _).2]; exact pow_ne_zero _ ha)
  simpa only [single ha,base,Function.iterate_one,Native.step,off] using hl

end TriOctagon.PhaseResponse
