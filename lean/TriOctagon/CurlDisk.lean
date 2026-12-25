module

public import TriOctagon.CircleWire

/-!
# GM04 C04. Converting the two wire integrals to disk integrals

Apply the polar Green identity to a linear combination. With w = 0
it gives the potential, with q = 0 it gives the projected curl.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CurlDisk

open CircleWire Stores Forces NewtonKernel MomentLaw Real MeasureTheory Set
open scoped Interval

def L (q w v X : V) := (1/magnitude X)*dot v q - grad X (cross w v)
def P (q w v X u : V) := -grad X u*dot v q + hess X u (cross w v)

def chart (p q w : V) : Green.Chart where
  A := fun r θ => L q w x (loc p r θ)
  B := fun r θ => L q w y (loc p r θ)
  Ax := fun r θ => P q w x (loc p r θ) x
  Ay := fun r θ => P q w x (loc p r θ) y
  Bx := fun r θ => P q w y (loc p r θ) x
  By := fun r θ => P q w y (loc p r θ) y

theorem linear (q w v X : V) (c d : ℝ) :
    P q w v X (c • x + d • y) = c * P q w v X x + d * P q w v X y := by
  simp only [P,grad,hess,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rate {s : ℝ → V} {u : V} {t : ℝ} (hs : HasDerivAt s (-u) t)
    (hp : 0 < magnitude (s t)) (q w v : V) :
    HasDerivAt (fun t => L q w v (s t)) (P q w v (s t) u) t := by
  convert ((newton_rate hs hp).mul_const (dot v q)).sub (hessian_rate (cross w v) hs hp) using 1
  · rfl
  simp only [P,grad,hess,dot,Pi.neg_apply]
  ring

theorem radius_rate {p : V} {r θ : ℝ} (hp : 0 < magnitude (loc p r θ)) (q w v : V) :
    HasDerivAt (fun t => L q w v (loc p t θ))
      (cos θ*P q w v (loc p r θ) x + sin θ*P q w v (loc p r θ) y) r := by
  have he : E θ = cos θ • x + sin θ • y := by
    funext i
    fin_cases i <;> simp [x,y,E]
  have hd : HasDerivAt (fun t => loc p t θ) (-E θ) r := by
    simpa [loc] using ((hasDerivAt_id' r).smul_const (-E θ)).const_add p
  rw [← linear,← he]
  exact rate hd hp q w v

theorem angle_rate {p : V} {r θ : ℝ} (hp : 0 < magnitude (loc p r θ)) (q w v : V) :
    HasDerivAt (fun t => L q w v (loc p r t))
      (r*(-sin θ*P q w v (loc p r θ) x + cos θ*P q w v (loc p r θ) y)) θ := by
  have he : r • T θ = (r*(-sin θ)) • x + (r*cos θ) • y := by
    funext i
    fin_cases i <;> simp [x,y,T]
  have hE : HasDerivAt E (T θ) θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_cos θ
    · exact hasDerivAt_sin θ
    · exact hasDerivAt_const θ (0:ℝ)
  have hd : HasDerivAt (fun t => loc p r t) (-(r • T θ)) θ := by
    simpa [loc] using (hE.fun_neg.const_smul r).const_add p
  rw [mul_add,← mul_assoc,← mul_assoc,← linear,← he]
  exact rate hd hp q w v

theorem rim (p q w : V) (r θ : ℝ) :
    Green.rim (chart p q w) r θ = line p r q θ + flux p r w θ := by
  simp [Green.rim,chart,L,grad,CircleWire.line,flux,dot,cross,T,x,y]
  ring

theorem trace_free {X : V} (hp : 0 < magnitude X) :
    dot X X * invR 5 X = invR 3 X := by
  rw [show dot X X = magnitude X^2 from (sq_sqrt (KernBound.positive X)).symm,invR,invR]
  field_simp

theorem curl {p : V} {r θ : ℝ} (hp : 0 < magnitude (loc p r θ)) (q w : V) :
    Green.curl (chart p q w) r θ =
      grad (loc p r θ) (cross z q) + hess (loc p r θ) z w := by
  have hz := trace_free hp
  simp [Green.curl,chart,P,grad,hess,x,y,z,cross,dot]
  simp only [dot] at hz
  linear_combination -(3*w 2) * hz

theorem cont_L {p : V} {r θ : ℝ} (hp : 0 < magnitude (loc p r θ)) (q w v : V) :
    ContinuousAt (fun X : ℝ × ℝ => L q w v (loc p X.1 X.2)) (r,θ) := by
  unfold L grad invR
  refine ContinuousAt.sub (ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ hp.ne')
    continuousAt_const) (ContinuousAt.mul ?_ (ContinuousAt.div continuousAt_const ?_
      (pow_ne_zero 3 hp.ne')))
  all_goals simp only [magnitude,loc,E,dot]; fun_prop

theorem cont_P {p : V} {r θ : ℝ} (hp : 0 < magnitude (loc p r θ)) (q w v u : V) :
    ContinuousAt (fun X : ℝ × ℝ => P q w v (loc p X.1 X.2) u) (r,θ) := by
  have hn (n : ℕ) : ContinuousAt (fun X : ℝ × ℝ => invR n (loc p X.1 X.2)) (r,θ) := by
    unfold invR
    refine ContinuousAt.div continuousAt_const ?_ (pow_ne_zero n hp.ne')
    unfold magnitude loc E dot
    fun_prop
  unfold P grad hess
  refine ContinuousAt.add (ContinuousAt.mul (ContinuousAt.neg (ContinuousAt.mul ?_ (hn _)))
    continuousAt_const) (ContinuousAt.sub (ContinuousAt.mul ?_ (hn _))
      (ContinuousAt.mul continuousAt_const (hn _)))
  all_goals simp only [loc,E,dot]; fun_prop

def Outside (p : V) (a : ℝ) : Prop := ∀ r ∈ [[0,a]], ∀ θ, 0 < magnitude (loc p r θ)

theorem regular {p : V} {a : ℝ} (hp : Outside p a) (q w : V) :
    Green.Regular (chart p q w) a := by
  have hd (r : ℝ) (hr : r ∈ [[0,a]]) (θ : ℝ) :
      ContinuousAt (Function.uncurry (Green.radialDiff (chart p q w))) (r,θ) ∧
      ContinuousAt (Function.uncurry (Green.curl (chart p q w))) (r,θ) := by
    have h₁ := cont_L (hp r hr θ) q w x
    have h₂ := cont_L (hp r hr θ) q w y
    have h₃ := cont_P (hp r hr θ) q w x x
    have h₄ := cont_P (hp r hr θ) q w x y
    have h₅ := cont_P (hp r hr θ) q w y x
    have h₆ := cont_P (hp r hr θ) q w y y
    have c : ContinuousAt (fun p : ℝ × ℝ => cos p.2) (r,θ) := by fun_prop
    have s : ContinuousAt (fun p : ℝ × ℝ => sin p.2) (r,θ) := by fun_prop
    exact ⟨((s.neg.mul h₁).add (c.mul h₂)).add (continuousAt_fst.mul
      ((s.neg.mul ((c.mul h₃).add (s.mul h₄))).add
        (c.mul ((c.mul h₅).add (s.mul h₆))))), h₅.sub h₄⟩
  refine ⟨fun r hr θ _ => radius_rate (hp r hr θ) q w x,
    fun r hr θ _ => radius_rate (hp r hr θ) q w y,
    fun r hr θ _ => angle_rate (hp r hr θ) q w x,
    fun r hr θ _ => angle_rate (hp r hr θ) q w y,?_,?_,?_,?_,?_⟩
  · intro r _
    simp [chart,loc,E]
  · intro r hr
    exact Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr
      fun θ => (hd r hr θ).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)) _ _
  · intro r hr
    exact Continuous.intervalIntegrable (continuous_iff_continuousAt.mpr
      fun θ => (hd r hr θ).2.comp (continuousAt_const.prodMk_nhds continuousAt_id)) _ _
  · intro θ _
    exact ContinuousOn.intervalIntegrable fun r hr =>
      ((hd r hr θ).1.comp (f := fun t => (t,θ)) (by fun_prop)).continuousWithinAt
  · have hc : ContinuousOn (Function.uncurry (Green.radialDiff (chart p q w)))
        ([[0,a]] ×ˢ [[0,2*π]]) :=
      fun x hx => (hd x.1 hx.1 x.2).1.continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem green {c : Green.Chart} {a : ℝ} (ha : 0 < a)
    (hc : Green.Regular c a) {f : Green.Polar}
    (he : ∀ r ∈ [[0,a]], ∀ θ, Green.curl c r θ = f r θ) :
    DiskSource.Good a f ∧
    Green.disk a f = a*(∫ θ in (0:ℝ)..2*π, Green.rim c a θ) := by
  have hu (r : ℝ) (hr : r ∈ [[0,a]]) : Green.curl c r = f r := funext (he r hr)
  have ht (r : ℝ) (hr : r ∈ [[0,a]]) := Green.turn hc hr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    have hs : r ∈ [[0,a]] := by simpa [uIcc_of_le ha.le] using hr
    rw [← hu r hs]
    exact hc.flux r hs
  · have hi := hc.swap
    rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at hi
    rw [intervalIntegrable_iff,IntegrableOn]
    apply hi.integral_prod_left.congr
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
    have hs : r ∈ [[0,a]] := uIoc_subset_uIcc hr
    have hm := ht r hs
    rw [hu r hs,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
      ← uIoc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hm
    exact hm
  · have hh : Green.disk a f = Green.disk a (Green.curl c) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hu r hr]
    rw [hh]
    have hm := Green.stokes ha hc
    rw [Contour.continuousReading,Green.average] at hm
    field_simp at hm
    linarith

def circle : Translation.Frame where
  dir θ := -E θ
  speed θ := unit_neg _ (unit_E θ)
  turn θ := by
    funext i
    fin_cases i <;> simp [E]

theorem field_disk {p : V} {a : ℝ} (ha : 0 < a) (hp : Outside p a) (g j : ℝ) (w : V) :
    DiskSource.Good a (Translation.values p z w circle) ∧
    field g j a p w = factor g j * Green.disk a (Translation.values p z w circle) := by
  have hf (r) (hr : r ∈ [[0,a]]) (θ) :
      Green.curl (chart p 0 w) r θ = Translation.values p z w circle r θ := by
    rw [curl (hp r hr θ)]
    simp [grad,cross,dot,Translation.values,circle,loc]
  have hr : Green.rim (chart p 0 w) a = flux p a w := by
    funext θ
    rw [rim]
    simp [CircleWire.line,dot]
  obtain ⟨hi,he⟩ := green ha (regular hp 0 w) hf
  exact ⟨hi,by rw [he,hr,CircleWire.field,mul_assoc]⟩

theorem potential_disk {p : V} {a : ℝ} (ha : 0 < a) (hp : Outside p a) (g j : ℝ) (q : V) :
    potential g j a p q =
      factor g j * Green.disk a (fun r θ => grad (loc p r θ) (cross z q)) := by
  have hf (r) (hr : r ∈ [[0,a]]) (θ) :
      Green.curl (chart p q 0) r θ = grad (loc p r θ) (cross z q) := by
    rw [curl (hp r hr θ)]
    simp [hess,dot]
  have hr : Green.rim (chart p q 0) a = CircleWire.line p a q := by
    funext θ
    rw [rim]
    simp [flux,dot]
  rw [(green ha (regular hp q 0) hf).2,hr,CircleWire.potential,mul_assoc]

end TriOctagon.CurlDisk
