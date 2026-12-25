module

public import TriOctagon.M2Series

/-! Jets at the seed amplitude h. An even jet retains through h⁴ and
has a locally bounded h⁶ remainder coefficient. Odd jets add a factor h. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Filter Topology
open M2Series (Bound)

def EvenJ (f : ℝ → ℝ) (a b c : ℝ) :=
  ∃ r : ℝ → ℝ, Bound r ∧ ∀ᶠ t in 𝓝 (0:ℝ), f t = a + t^2*b + t^4*c + t^6*r t
def OddJ (f : ℝ → ℝ) (a b c : ℝ) :=
  ∃ q : ℝ → ℝ, EvenJ q a b c ∧ ∀ᶠ t in 𝓝 (0:ℝ), f t = t*q t

variable {f g : ℝ → ℝ} {a b c d e l : ℝ}

theorem EvenJ.limit (h : EvenJ f a b c) : Tendsto f (𝓝 0) (𝓝 a) := by
  obtain ⟨r,hr,he⟩ := h
  have h' : M2Series.E2 f a b := by
    refine ⟨_,(Bound.const c).add ((Bound.monomial 2).mul hr),?_⟩
    filter_upwards [he] with t ht
    rw [ht]
    ring
  exact h'.limit

theorem EvenJ.congr (h : EvenJ f a b c) (he : f =ᶠ[𝓝 0] g) : EvenJ g a b c := by
  obtain ⟨r,hr,hm⟩ := h
  exact ⟨r,hr,he.symm.trans hm⟩

theorem EvenJ.const (a : ℝ) : EvenJ (fun _ => a) a 0 0 := ⟨_,Bound.const 0,by simp⟩

theorem EvenJ.add (h : EvenJ f a b c) (hg : EvenJ g d e l) :
    EvenJ (fun t => f t + g t) (a+d) (b+e) (c+l) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu]
  ring

theorem EvenJ.sub (h : EvenJ f a b c) (hg : EvenJ g d e l) :
    EvenJ (fun t => f t - g t) (a-d) (b-e) (c-l) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu]
  ring

theorem EvenJ.mul (h : EvenJ f a b c) (hg : EvenJ g d e l) :
    EvenJ (fun t => f t * g t) (a*d) (a*e+b*d) (a*l+b*e+c*d) := by
  have hq := Bound.of_limit hg.limit
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  have h₂ := (Bound.const l).add ((Bound.monomial 2).mul hs)
  have h₁ := (Bound.const e).add ((Bound.monomial 2).mul h₂)
  refine ⟨_,(((hr.mul hq).add ((Bound.const c).mul h₁)).add ((Bound.const b).mul h₂)).add
    ((Bound.const a).mul hs),?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu]
  ring

theorem EvenJ.shift (h : EvenJ f a b c) : EvenJ (fun t => t^2*f t) 0 a b := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨_,(Bound.const c).add ((Bound.monomial 2).mul hr),?_⟩
  filter_upwards [he] with t ht
  rw [ht]
  ring

theorem EvenJ.root (h : EvenJ f 1 b c) :
    EvenJ (fun t => Real.sqrt (f t)) 1 (b/2) (c/2-b^2/8) := by
  let u := b/2
  let v := c/2-b^2/8
  let den (t : ℝ) := Real.sqrt (f t) + (1+t^2*u+t^4*v)
  have hp : Tendsto (fun t : ℝ => 1+t^2*u+t^4*v) (𝓝 0) (𝓝 1) := by
    have hh : Continuous (fun t : ℝ => 1+t^2*u+t^4*v) := by fun_prop
    simpa using hh.tendsto 0
  have hd : Tendsto den (𝓝 0) (𝓝 2) := by
    simpa only [Real.sqrt_one,one_add_one_eq_two] using h.limit.sqrt.add hp
  have hh := h.limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨r,hr,he⟩ := h
  refine ⟨_,((hr.sub (Bound.const (2*u*v))).sub ((Bound.monomial 2).mul (Bound.const (v^2)))).mul
    (Bound.of_limit (hd.inv₀ (by norm_num))),?_⟩
  filter_upwards [he,hh,hd.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))] with t ht hx hy
  change 0 < f t at hx
  change 0 < den t at hy
  change Real.sqrt (f t) = 1+t^2*u+t^4*v + t^6*((r t-2*u*v-t^2*v^2)*(den t)⁻¹)
  rw [← sub_eq_iff_eq_add',← mul_assoc,← div_eq_mul_inv,eq_div_iff hy.ne']
  unfold den u v
  linear_combination Real.sq_sqrt hx.le + ht

theorem EvenJ.recip (h : EvenJ f 1 b c) :
    EvenJ (fun t => (f t)⁻¹) 1 (-b) (b^2-c) := by
  have hh := h.limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hd := Bound.of_limit (h.limit.inv₀ one_ne_zero)
  obtain ⟨r,hr,he⟩ := h
  have hp := (Bound.const c).add ((Bound.monomial 2).mul hr)
  have hq := (Bound.const b).add ((Bound.monomial 2).mul hp)
  refine ⟨_,(((Bound.const b).mul hp).sub (((Bound.const (b^2-c)).mul hq).add hr)).mul hd,?_⟩
  filter_upwards [he,hh] with t ht hx
  change 0 < f t at hx
  field_simp
  rw [ht]
  ring

theorem OddJ.limit (h : OddJ f a b c) : Tendsto f (𝓝 0) (𝓝 0) := by
  obtain ⟨r,hr,he⟩ := h
  rw [tendsto_congr' he]
  simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul hr.limit

theorem OddJ.congr (h : OddJ f a b c) (he : f =ᶠ[𝓝 0] g) : OddJ g a b c := by
  obtain ⟨r,hr,hm⟩ := h
  exact ⟨r,hr,he.symm.trans hm⟩

theorem OddJ.add (h : OddJ f a b c) (hg : OddJ g d e l) :
    OddJ (fun t => f t + g t) (a+d) (b+e) (c+l) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu,mul_add]

theorem OddJ.sub (h : OddJ f a b c) (hg : OddJ g d e l) :
    OddJ (fun t => f t - g t) (a-d) (b-e) (c-l) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu,mul_sub]

theorem OddJ.mul (h : OddJ f a b c) (hg : EvenJ g d e l) :
    OddJ (fun t => f t * g t) (a*d) (a*e+b*d) (a*l+b*e+c*d) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨_,hr.mul hg,?_⟩
  filter_upwards [he] with t ht
  rw [ht,mul_assoc]

theorem OddJ.scale (h : OddJ f a b c) (k : ℝ) :
    OddJ (fun t => k*f t) (k*a) (k*b) (k*c) := by
  simpa [mul_comm] using h.mul (EvenJ.const k)

theorem OddJ.product (h : OddJ f a b c) (hg : OddJ g d e l) :
    EvenJ (fun t => f t*g t) 0 (a*d) (a*e+b*d) := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨s,hs,hf⟩ := hg
  refine (hr.mul hs).shift.congr ?_
  filter_upwards [he,hf] with t ht hu
  rw [ht,hu]; ring

end TriOctagon.PhaseResponse
