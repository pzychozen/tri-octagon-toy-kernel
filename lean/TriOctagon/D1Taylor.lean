module

public import TriOctagon.D1Signs

/-! Ordinary Taylor coefficients through degree three with an analytic
remainder. Coefficients here include the inverse factorial. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Filter Topology

def J (f : ℝ → ℝ) (a b c d : ℝ) := ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧
  ∀ᶠ t in 𝓝 0, f t = a + t*b + t^2*c + t^3*d + t^4*r t

variable {f g : ℝ → ℝ} {a b c d e k l m : ℝ}

theorem J.expand (hf : AnalyticAt ℝ f 0) :
    ∃ b c d : ℝ, J f (f 0) b c d := by
  let D (u : ℝ → ℝ) := dslope u 0
  refine ⟨D f 0,D (D f) 0,D (D (D f)) 0,D (D (D (D f))),
    ((((hf.dslope 0).dslope 0).dslope 0).dslope 0),Eventually.of_forall fun t => ?_⟩
  have he (u : ℝ → ℝ) : u t = u 0 + t*D u t := by
    simpa [D,add_comm] using (eq_add_of_sub_eq' (show u t-u 0 = t*D u t by
      simpa [D] using (sub_smul_dslope u 0 t).symm))
  rw [he f,he (D f),he (D (D f)),he (D (D (D f)))]
  ring

theorem J.congr (hf : J f a b c d) (he : f =ᶠ[𝓝 0] g) : J g a b c d := by
  obtain ⟨r,hr,ht⟩ := hf
  exact ⟨r,hr,he.symm.trans ht⟩

theorem J.coeff (hf : J f a b c d) (hg : J g e k l m) (he : f =ᶠ[𝓝 0] g) :
    a = e ∧ b = k ∧ c = l ∧ d = m := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  have hz := hf.filter_mono (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
  have hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 ∧
      a+t*b+t^2*c+t^3*d+t^4*r t = e+t*k+t^2*l+t^3*m+t^4*s t := by
    filter_upwards [self_mem_nhdsWithin,hz,hg.filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds] with t hn ha hb hc
    exact ⟨hn,ha.symm.trans (hc.trans hb)⟩
  have ha : a = e := by
    simpa using ((hf.and (hg.and he)).self_of_nhds.1.symm.trans
      ((hf.and (hg.and he)).self_of_nhds.2.2.trans (hf.and (hg.and he)).self_of_nhds.2.1))
  have hr' := hr.continuousAt
  have hs' := hs.continuousAt
  have eq (F G : ℝ → ℝ) (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
      (h : F =ᶠ[𝓝[≠] 0] G) : F 0 = G 0 :=
    tendsto_nhds_unique (hF.continuousWithinAt.congr' h) hG.continuousWithinAt
  subst e
  have hb : b = k := by
    suffices hb : (b+0*c+0^2*d+0^3*r 0) = (k+0*l+0^2*m+0^3*s 0) by simpa using hb
    apply eq (fun t => b+t*c+t^2*d+t^3*r t) (fun t => k+t*l+t^2*m+t^3*s t) (by fun_prop) (by fun_prop)
    filter_upwards [hu] with t ht
    apply mul_left_cancel₀ ht.1
    linear_combination ht.2
  subst k
  have hc : c = l := by
    suffices hc : (c+0*d+0^2*r 0) = (l+0*m+0^2*s 0) by simpa using hc
    apply eq (fun t => c+t*d+t^2*r t) (fun t => l+t*m+t^2*s t) (by fun_prop) (by fun_prop)
    filter_upwards [hu] with t ht
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.1)
    linear_combination ht.2
  subst l
  refine ⟨rfl,rfl,rfl,?_⟩
  suffices hd : (d+0*r 0) = (m+0*s 0) by simpa using hd
  apply eq (fun t => d+t*r t) (fun t => m+t*s t) (by fun_prop) (by fun_prop)
  filter_upwards [hu] with t ht
  apply mul_left_cancel₀ (pow_ne_zero 3 ht.1)
  linear_combination ht.2

theorem J.const (a : ℝ) : J (fun _ => a) a 0 0 0 :=
  ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ => by ring⟩

theorem J.var : J (fun t => t) 0 1 0 0 :=
  ⟨fun _ => 0,analyticAt_const,Eventually.of_forall fun _ => by ring⟩

theorem J.add (hf : J f a b c d) (hg : J g e k l m) :
    J (fun t => f t + g t) (a+e) (b+k) (c+l) (d+m) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [hf,hg] with t hu hv
  simp only [hu,hv,Pi.add_apply]; ring

theorem J.sub (hf : J f a b c d) (hg : J g e k l m) :
    J (fun t => f t - g t) (a-e) (b-k) (c-l) (d-m) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [hf,hg] with t hu hv
  simp only [hu,hv,Pi.sub_apply]; ring

theorem J.mul (hf : J f a b c d) (hg : J g e k l m) :
    J (fun t => f t * g t) (a*e) (a*k+b*e) (a*l+b*k+c*e) (a*m+b*l+c*k+d*e) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨fun t => b*m+c*l+d*k + t*(c*m+d*l) + t^2*(d*m) +
    r t*(e+t*k+t^2*l+t^3*m+t^4*s t) + s t*(a+t*b+t^2*c+t^3*d),?_,?_⟩
  · apply ContDiffAt.analyticAt
    have := hr.contDiffAt (n := ⊤)
    have := hs.contDiffAt (n := ⊤)
    fun_prop
  filter_upwards [hf,hg] with t hu hv
  rw [hu,hv]; ring

theorem J.scale (u : ℝ) (hf : J f a b c d) :
    J (fun t => u*f t) (u*a) (u*b) (u*c) (u*d) := by
  simpa using (J.const u).mul hf

theorem J.change (hf : J f a b c d) (ha : a = e) (hb : b = k) (hc : c = l) (hd : d = m) :
    J f e k l m := by rwa [← ha,← hb,← hc,← hd]

theorem J.pre (u : ℝ) (hf : J f a b c d) :
    J (fun t => f (u*t)) a (u*b) (u^2*c) (u^3*d) := by
  obtain ⟨r,hr,hf⟩ := hf
  have hu : AnalyticAt ℝ (fun t => u*t) 0 := analyticAt_const.mul analyticAt_id
  have hz : AnalyticAt ℝ (fun t => r (u*t)) 0 := by
    exact AnalyticAt.comp (f := fun t => u*t) (by simpa using hr) hu
  refine ⟨_,(analyticAt_const (v := u^4)).mul hz,?_⟩
  have ht : Tendsto (fun t => u*t) (𝓝 0) (𝓝 0) := by simpa using hu.continuousAt.tendsto
  filter_upwards [ht.eventually hf] with t hc
  simp only [hc,Pi.mul_apply]; ring

theorem J.cubic_limit (hf : J f 0 0 0 d) :
    Tendsto (fun t => f t / (2*t^3)) (𝓝[≠] 0) (𝓝 (d/2)) := by
  obtain ⟨r,hr,hf⟩ := hf
  have hc : ContinuousAt (fun t => (d+t*r t)/2) 0 := by have := hr.continuousAt; fun_prop
  apply Tendsto.congr' _ (show Tendsto (fun t => (d+t*r t)/2) (𝓝[≠] 0) (𝓝 (d/2)) by
    simpa using hc.continuousWithinAt (s := ({0}:Set ℝ)ᶜ) |>.tendsto)
  filter_upwards [self_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds] with t hn he
  have hx : t ≠ 0 := hn
  rw [he]
  field_simp
  ring

theorem J.div (hf : J f a b c d) (u : ℝ) :
    J (fun t => f t / u) (a/u) (b/u) (c/u) (d/u) := by
  simpa only [div_eq_inv_mul] using hf.scale u⁻¹

theorem J.compose (hf : J f a b c d) (hg : J g 0 k l m) (ha : AnalyticAt ℝ g 0) :
    J (fun t => f (g t)) a (b*k) (b*l+c*k^2) (b*m+2*c*k*l+d*k^3) := by
  obtain ⟨r,hr,hf⟩ := hf
  have he : g 0 = 0 := by obtain ⟨s,hs,hb⟩ := hg; simpa using hb.self_of_nhds
  have hw : AnalyticAt ℝ (fun t => r (g t)) 0 :=
    AnalyticAt.comp (f := g) (by rwa [he]) ha
  obtain ⟨_,_,_,hj⟩ := J.expand hw
  have hs := hg.mul hg
  have hu := (((((J.const a).add (hg.scale b)).add (hs.scale c)).add
    ((hs.mul hg).scale d)).add ((hs.mul hs).mul hj))
  simp only [zero_mul,mul_zero,add_zero,zero_add] at hu
  refine (hu.change rfl (by ring) (by ring) (by ring)).congr ?_
  have ht := ha.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually hf] with t hc
  rw [hc]
  ring

end TriOctagon.D1
