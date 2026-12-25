module

public import TriOctagon.PhaseScaleJet
public import TriOctagon.Alternating

/-! The real angle is even in seed height. Its derivatives below the fourth order vanish for all finite iterates in the local parameter domain. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse M2Series Real

theorem finite_low (g ε φ z : ℝ) (n : ℕ) :
    ∃ j c, Low (fun t => run g ε φ n t z) j c φ ∧ j.A = ((1-3*g)*(1-9*z))^n := by
  induction n with
  | zero =>
    refine ⟨⟨1,0,0,1,0,0⟩,⟨0,0,0,0,0,0⟩,⟨?_,?_⟩,by simp⟩
    · intro i
      simpa [PhaseResponse.run,seed,x] using E2.const 1
    · intro i
      refine ⟨_,?_,Eventually.of_forall (fun _ => rfl)⟩
      simpa [v,y] using E2.const (q φ i)
  | succ n ih =>
    obtain ⟨j,c,h,hj⟩ := ih
    have hx := (h.pre g ε).sync z
    simp only [PhaseResponse.run,Function.iterate_succ_apply',Native.step]
    refine ⟨_,_,hx,?_⟩
    simp only [rotated,amplitude,hj,pow_succ]
    ring

theorem Low.projection {f : ℝ → Tri} {j : J} {c : Common}
    (h : Low f j c φ) (w : Vec) :
    O3 (fun t => measure (f t) w)
      (triple (fun _ => 1) (y j φ) w)
      (triple (fun _ => 1) (v j c φ) w + triple (x j c φ) (y j φ) w) := by
  have he (a b : Site) (r : ℝ) := (((h.imag b).mulEven (h.real a)).sub
    ((h.imag a).mulEven (h.real b))).scale r
  convert ((he 1 2 (w 0)).add (he 2 0 (w 1))).add (he 0 1 (w 2)) using 1
  · funext t; unfold Angular.measure triple; ring
  all_goals unfold triple; ring

theorem Low.cross {f : ℝ → Tri} {j : J} {c : Common}
    (h : Low f j c φ) :
    O3 (fun t => measure (f t) (q φ)) 0 0 ∧
    ∃ d, O3 (fun t => measure (f t) (perp φ)) (j.A*√3) d := by
  have hk := (plane φ).1
  have hy : sum (y j φ) = 0 := by
    unfold sum at *
    unfold y
    linear_combination j.A*hk
  have hs : spin (y j φ) (q φ) = 0 := by unfold spin y; ring
  have hv : spin (v j c φ) (q φ) = 0 := by unfold spin v; ring
  constructor
  · simpa only [triple_plane _ _ _ hk,hy,hs,hv,mul_zero,zero_mul,sub_zero,
      zero_div,add_zero,show spin (fun _ => 1) (q φ) = 0 by simp [spin]] using h.projection (q φ)
  · have he : triple (fun _ => 1) (y j φ) (perp φ) = j.A*√3 := by
      rw [← (spin_perp φ).1]
      unfold triple spin y
      ring
    have ht := h.projection (perp φ)
    rw [he] at ht
    exact ⟨_,ht⟩

theorem vanish {f : ℝ → ℝ} (h : O3 f 0 0) {n : ℕ} (hn : n ≤ 3) :
    Tendsto (fun t => f t / t^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨q,⟨r,⟨A,hA⟩,hr⟩,hq⟩ := h
  apply squeeze_zero_norm' (a:=fun t => |t|^(4-n)*A)
  · filter_upwards [hA.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds,
      hq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ha he hi ht
    change t ≠ 0 at ht
    rw [hi,he,show t * (0+t^2*0+t^4*r t) / t^(n+1) = t^(4-n)*r t by
      rw [div_eq_iff (pow_ne_zero _ ht),mul_right_comm,← pow_add,
        show 4-n+(n+1) = 5 by omega]; ring,norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  · have hx : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [zero_pow (show 4-n ≠ 0 by omega)] using (hx.abs.pow (4-n)).mul_const A

theorem lower_limit {z : ℝ} (hb : (1-3*g)*(1-9*z) ≠ 0) (ε φ : ℝ)
    (n k : ℕ) (hk : k ≤ 3) :
    Tendsto (fun t => angle (run g ε φ n t z) φ / t^k) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨j,c,h,hj⟩ := finite_low g ε φ z n
  obtain ⟨hn,_,⟨v,hv,hd⟩⟩ := h.cross
  have he : Tendsto (fun t => measure (run g ε φ n t z) (perp φ)/t)
      (𝓝[≠] 0) (𝓝 (j.A*√3)) := by
    apply (hv.limit.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h1 h2
    rw [h1,mul_div_cancel_left₀ _ (show t ≠ 0 from h2)]
  have ha : j.A*√3 ≠ 0 := mul_ne_zero (hj ▸ pow_ne_zero _ hb) (by positivity)
  let r (t : ℝ) := -measure (run g ε φ n t z) (q φ) / measure (run g ε φ n t z) (perp φ)
  have hr (m : ℕ) (hm : m ≤ 3) : Tendsto (fun t => r t / t^m) (𝓝[≠] 0) (𝓝 0) := by
    have hz := (vanish hn hm).neg.div he ha
    rw [neg_zero,zero_div] at hz
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin,he.eventually_ne ha] with t ht hu
    change t ≠ 0 at ht
    have hp : measure (run g ε φ n t z) (perp φ) ≠ 0 := by intro h'; apply hu; rw [h',zero_div]
    simp only [r,Pi.div_apply]
    field_simp; ring
  have hw : Tendsto (dslope arctan 0) (𝓝 0) (𝓝 1) := by
    simpa [dslope_same,(hasDerivAt_arctan _).deriv] using
      (continuousAt_dslope_same.mpr (differentiableAt_arctan 0)).tendsto
  have hu : Tendsto r (𝓝[≠] 0) (𝓝 0) := by simpa using hr 0 (by decide)
  have hs := (hr k hk).mul (hw.comp hu)
  rw [zero_mul] at hs
  apply hs.congr'
  exact Eventually.of_forall fun t => by
    change r t / t^k * dslope arctan 0 (r t) = arctan (r t)/t^k
    rw [div_mul_eq_mul_div]
    simp [show r t * dslope arctan 0 (r t) = arctan (r t) by simpa using sub_smul_dslope arctan 0 (r t)]

theorem parity (g ε φ z t : ℝ) (n : ℕ) :
    angle (run g ε φ n (-t) z) φ = angle (run g ε φ n t z) φ := by
  have e : run g ε φ n (-t) z = Readouts.mirror (run g ε φ n t z) := by
    induction n with
    | zero => funext i; apply Complex.ext <;> simp [PhaseResponse.run,seed,Readouts.mirror]
    | succ n ih =>
      simp only [PhaseResponse.run,Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
      exact Alternating.F_mirror ⟨ε,g,z,1,0⟩ _
  have h (v : Tri) (w : Vec) : measure (Readouts.mirror v) w = -measure v w := by
    simp only [Angular.measure,triple,Readouts.mirror,Complex.conj_re,Complex.conj_im]; ring
  rw [e,angle,angle,h,h,neg_neg,div_neg,neg_div]

end TriOctagon.PhaseScale
