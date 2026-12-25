module

public import TriOctagon.Sampling

/-!
# GM04 C04. The curl of the circular inverse-distance line integral

Translate the center to the origin and choose the oriented wire plane
as xy. All test vectors are in that same orthonormal frame.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CircleWire

open Stores Forces NewtonKernel MomentLaw Real MeasureTheory Set Topology

def x : V := ![1,0,0]
def y : V := ![0,1,0]
def z : V := ![0,0,1]
def E (θ : ℝ) : V := ![cos θ,sin θ,0]
def T (θ : ℝ) : V := ![-sin θ,cos θ,0]
def loc (p : V) (a θ : ℝ) := p + a • (-E θ)
def factor (g j : ℝ) := g*j/(4*π)

def line (p : V) (a : ℝ) (w : V) (θ : ℝ) :=
  (1 / magnitude (loc p a θ)) * dot (T θ) w

def potential (g j a : ℝ) (p w : V) :=
  factor g j * a * (∫ θ in (0:ℝ)..2*π, line p a w θ)

def flux (p : V) (a : ℝ) (w : V) (θ : ℝ) :=
  dot (cross (T θ) (loc p a θ)) w * invR 3 (loc p a θ)

def field (g j a : ℝ) (p w : V) :=
  factor g j * a * (∫ θ in (0:ℝ)..2*π, flux p a w θ)

def term (g j a : ℝ) (p w v : V) :=
  deriv (fun t : ℝ => potential g j a (p+t • v) (cross w v)) 0

/-- The coordinate identity (curl V)·w = ∑ᵢ ∂ᵢ(V·(w × eᵢ)). -/
def rotation (g j a : ℝ) (p w : V) :=
  term g j a p w x + term g j a p w y + term g j a p w z

theorem basis : dot x x = 1 ∧ dot y y = 1 ∧ dot z z = 1 := by norm_num [x,y,z,dot]

theorem unit_E (θ : ℝ) : dot (E θ) (E θ) = 1 := by
  simp [E,dot]
  nlinarith [sin_sq_add_cos_sq θ]

theorem unit_T (θ : ℝ) : dot (T θ) (T θ) = 1 := by
  simp [T,dot]
  nlinarith [sin_sq_add_cos_sq θ]

theorem unit_neg (u : V) (hu : dot u u = 1) : dot (-u) (-u) = 1 := by simpa [dot] using hu

theorem along {r d t : ℝ} {p v : V} (hv : dot v v = 1)
    (hr : 0 < r) (hp : r ≤ magnitude p) (ht : |t| ≤ d) :
    r-d ≤ magnitude (p + t • v) := by
  have hu := unit_sq (hr.trans_le hp)
  have h := project hu v
  rw [magnitude,hv,sqrt_one] at h
  have hl := neg_le_abs (t*dot (unit p) v)
  rw [abs_mul] at hl
  have he : dot (unit p) p = magnitude p := by
    have hn := hr.trans_le hp
    rw [unit,dot_scale,show dot p p = magnitude p^2 from (sq_sqrt (KernBound.positive p)).symm]
    field_simp
  apply le_trans _ (Translation.vertical hu)
  rw [show dot (unit p) (p+t • v) = dot (unit p) p+t*dot (unit p) v by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring,he]
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg t)]

def apart (p : V) (a δ : ℝ) : Prop :=
  ∀ θ : ℝ, δ ≤ magnitude (loc p a θ)

def rate (p v w : V) (a θ : ℝ) :=
  grad (loc p a θ) v * dot (T θ) w

variable {p v : V} {δ a : ℝ}

theorem local_gap (hδ : 0 < δ) (hs : apart p a δ) (hv : dot v v = 1)
    {t : ℝ} (ht : t ∈ Ioo (-(δ/2)) (δ/2)) (θ : ℝ) :
    δ/2 ≤ magnitude (loc (p+t • v) a θ) := by
  rw [loc,add_right_comm,← loc]
  exact (show δ/2 = δ-δ/2 by ring).le.trans (along hv hδ (hs θ) (abs_lt.mpr ht).le)

theorem rate_continuous (hδ : 0 < δ) (hs : apart p a δ) (v w : V) :
    Continuous (rate p v w a) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hn := (hδ.trans_le (hs θ)).ne'
  unfold rate grad invR
  refine ContinuousAt.mul (ContinuousAt.mul ?_ (ContinuousAt.div continuousAt_const ?_
    (pow_ne_zero 3 hn))) ?_
  all_goals simp only [magnitude,loc,E,T,dot]; fun_prop

theorem line_rate (hδ : 0 < δ) (hs : apart p a δ) (hv : dot v v = 1)
    (g j : ℝ) (w : V) :
    HasDerivAt (fun t : ℝ => potential g j a (p+t • v) w)
      (factor g j * a * (∫ θ in (0:ℝ)..2*π, rate p v w a θ)) 0 := by
  let S := Ioo (-(δ/2)) (δ/2)
  have ho : S ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hp : 0 < δ/2 := by linarith
  have positive (t) (ht : t ∈ S) (θ : ℝ) := hp.trans_le (local_gap hδ hs hv ht θ)
  have hq : 0 ≤ (2:ℝ)*π := by positivity
  have ht : ∀ t ∈ S, IntervalIntegrable (line (p+t • v) a w) volume 0 (2*π) := by
    intro t h
    have hc : Continuous (line (p+t • v) a w) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      have hn := (positive t h θ).ne'
      unfold line
      refine ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ hn) ?_
      · unfold magnitude loc E dot
        fun_prop
      · unfold dot T
        fun_prop
    exact hc.intervalIntegrable _ _
  have hd := rate_continuous hδ hs v w
  have hr := DiskSource.under (F := fun t => line (p+t • v) a w)
    (G := fun t => rate (p+t • v) v w a) (f := fun _ => 1/(δ/2)^2*magnitude w)
    ho hq ht (by simpa using hd.intervalIntegrable (μ := volume) 0 (2*π))
    intervalIntegrable_const (by
      intro θ _ t ht'
      rw [rate,abs_mul]
      exact mul_le_mul ((WireRate.gradient_bound (positive t ht' θ) hv).trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le
          (local_gap hδ hs hv ht' θ) 2))) (project (unit_T θ) w) (abs_nonneg _) (by positivity))
    (by
      intro θ _ t ht'
      have hx : HasDerivAt (fun s : ℝ => loc (p+s • v) a θ) v t := by
        simpa [loc] using (((hasDerivAt_id' t).smul_const v).const_add p).add_const (a • (-E θ))
      exact (newton_rate hx (positive t ht' θ)).mul_const _)
  simpa [potential] using hr.const_mul (factor g j * a)

theorem identity (p w : V) (a θ : ℝ) :
    rate p x (cross w x) a θ + rate p y (cross w y) a θ + rate p z (cross w z) a θ =
      flux p a w θ := by
  simp [rate,flux,grad,x,y,z,dot,cross]
  ring

theorem curl (hδ : 0 < δ) (hs : apart p a δ) (g j : ℝ) (w : V) :
    rotation g j a p w = field g j a p w := by
  have hc (v : V) := (rate_continuous hδ hs v (cross w v)).intervalIntegrable
    (μ := volume) 0 (2*π)
  rw [rotation,term,term,term,(line_rate hδ hs basis.1 g j _).deriv,
    (line_rate hδ hs basis.2.1 g j _).deriv,(line_rate hδ hs basis.2.2 g j _).deriv,
    ← mul_add,← mul_add,field,← intervalIntegral.integral_add (hc x) (hc y),
    ← intervalIntegral.integral_add ((hc x).add (hc y)) (hc z)]
  exact congrArg (fun b => factor g j*a*b)
    (intervalIntegral.integral_congr (fun θ _ => identity p w a θ))

theorem axial_distance (a u θ : ℝ) :
    magnitude (loc (u • z) a θ) = sqrt (a^2+u^2) := by
  unfold magnitude
  congr 1
  simp [loc,dot,z,E]
  linear_combination a^2 * sin_sq_add_cos_sq θ

theorem axial (ha : 0 < a) (g j u : ℝ) (w : V) :
    potential g j a (u • z) w = 0 ∧
    rotation g j a (u • z) w = g*j*a^2/(2*sqrt (a^2+u^2)^3) * dot z w := by
  let b := sqrt (a^2+u^2)
  have hb : 0 < b := by unfold b; positivity
  have hp : apart (u • z) a b := fun θ => (axial_distance a u θ).ge
  have hl : line (u • z) a w = DiskAverage.tilt (w 1/b) (-w 0/b) := by
    funext θ
    rw [line,axial_distance]
    simp [dot,T,DiskAverage.tilt,b]
    ring
  have hf : flux (u • z) a w = fun θ =>
      DiskAverage.tilt (u*w 0/b^3) (u*w 1/b^3) θ + a*dot z w/b^3 := by
    funext θ
    rw [flux,invR,axial_distance]
    simp [cross,dot,z,loc,E,T,DiskAverage.tilt,b]
    linear_combination a*w 2*(1/sqrt (a^2+u^2)^3) * sin_sq_add_cos_sq θ
  have hi : Continuous (DiskAverage.tilt (u*w 0/b^3) (u*w 1/b^3)) := by
    unfold DiskAverage.tilt
    fun_prop
  rw [potential,hl,DiskAverage.centered,mul_zero,curl hb hp,field,hf,
    intervalIntegral.integral_add (hi.intervalIntegrable _ _) intervalIntegrable_const,
    DiskAverage.centered,intervalIntegral.integral_const,smul_eq_mul,zero_add,sub_zero]
  refine ⟨rfl,?_⟩
  change factor g j * a * _ = g*j*a^2/(2*b^3)*dot z w
  unfold factor
  field_simp
  ring

end TriOctagon.CircleWire
