module

public import TriOctagon.Coaxial
public import Mathlib.Analysis.Normed.Module.Convex

/-! The displaced test receiver. Delay statements apply to straight
travel with held sources. The disk is represented as the hull of its rim. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Receiver
open Shell Loops

def Q (p : Point) : Point := (p.2.2,p.1,p.2.1)
def body (o : Point) (R w : ℝ) := o + (R-w*Kc) • ez
def X (o : Point) (R : ℝ) := o + R • ez
def rim (o : Point) (R w t : ℝ) :=
  X o R + (w*radius) • ((Real.cos t) • ez + (Real.sin t) • ((1,0,0) : Point))

theorem proper (u v : Point) : dot (Q u) (Q v) = dot u v ∧
    cross (Q u) (Q v) = Q (cross u v) := by
  simp [dot,cross,Q]
  ring

theorem registered {w : ℝ} (hw : 0 < w) (R t : ℝ) (o : Point) :
    let e : Point := (1,0,0)
    let p := centre 0 w 0 + (w*radius) • (Real.cos t • axisY 0 + Real.sin t • ez)
    Q (nu 0) = (0,1,0) ∧ Q e = (0,1,0) ∧
    body o R w + Q (centre 0 w 0) = X o R ∧
    body o R w ≠ X o R ∧
    body o R w + Q p = rim o R w t := by
  have h : 0 < w*Kc := by unfold Kc; positivity
  dsimp only
  refine ⟨?_,rfl,?_,?_,?_⟩
  · simp [nu,cross,axisY,ez,Q]
  · simp [X,body,centre,axisY,ez,Q,Prod.ext_iff]
    ring
  · intro he
    have hh := congrArg (fun x : Point => x.2.2) he
    simp [body,X,ez] at hh
    exact h.ne' (mul_eq_zero.mpr hh)
  · simp [body,centre,axisY,ez,Q,rim,X,Prod.ext_iff]
    ring

theorem component (a w : ℝ) :
    let j := launch a
    dot (Q (nu 0)) (Equivariance.T j) = a*(57/400000) ∧
    radius*w = w*radius := by
  have e : Real.sqrt 3^2 = 3 := Real.sq_sqrt (by norm_num)
  simp [launch,Equivariance.T,dot,nu,cross,axisY,ez,Q]
  exact ⟨by linear_combination 19*a/400000*e, mul_comm _ _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every upper bound on all rim paths is also an upper bound on all disk
paths. No assertion about equality of minima is used. -/
theorem upper (C S : Set E) (r : ℝ) :
    (∀ y ∈ S, ∀ x ∈ convexHull ℝ C, dist x y ≤ r) ↔
    (∀ y ∈ S, ∀ x ∈ C, dist x y ≤ r) := by
  constructor
  · exact fun h y hy x hx => h y hy _ (subset_convexHull ℝ C hx)
  · intro h y hy x hx
    exact Metric.mem_closedBall.mp (convexHull_min
      (show C ⊆ Metric.closedBall y r from fun z hz => Metric.mem_closedBall.mpr (h y hy z hz))
      (convex_closedBall y r) hx)

def delays (C S : Set E) (c : ℝ) :=
  {t | ∃ x ∈ C, ∃ y ∈ S, dist x y / c = t}

theorem latest {C S : Set E} {c τ : ℝ} (hc : 0 < c)
    (h : IsGreatest (delays C S c) τ) :
    IsGreatest (delays (convexHull ℝ C) S c) τ := by
  obtain ⟨⟨p,hp,q,hq,he⟩,hb⟩ := h
  refine ⟨⟨p,subset_convexHull ℝ C hp,q,hq,he⟩,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (div_le_iff₀ hc).mpr ((upper C S _).mpr
    (fun v hv u hu => (div_le_iff₀ hc).mp (hb ⟨u,hu,v,hv,rfl⟩)) y hy x hx)

omit [NormedSpace ℝ E] in
theorem early {C S : Set E} {c τ t₀ t : ℝ} (h : IsLeast (delays C S c) τ)
    (ht : t < t₀+τ) {f : E → ℝ → ℝ} (hz : ∀ y ∈ S, ∀ u < t₀, f y u = 0) :
    ∀ x ∈ C, ∀ y ∈ S, f y (t-dist x y/c) = 0 := by
  intro x hx y hy
  exact hz y hy _ (by linarith [show τ ≤ dist x y/c from h.2 ⟨x,hx,y,hy,rfl⟩])

theorem plateau {C S : Set E} {c τ t₀ t : ℝ} (hc : 0 < c)
    (h : IsGreatest (delays C S c) τ) (ht : t₀+τ < t)
    {f : E → ℝ → ℝ} {F : E → ℝ} (hs : ∀ y ∈ S, ∀ u > t₀, f y u = F y) :
    ∃ δ > (0:ℝ), ∀ x ∈ convexHull ℝ C, ∀ z, dist z x < δ →
      ∀ y ∈ S, f y (t-dist z y/c) = F y := by
  refine ⟨(t-(t₀+τ))*c, mul_pos (sub_pos.mpr ht) hc,?_⟩
  intro x hx z hz y hy
  have hl := (div_le_iff₀ hc).mp (show dist x y/c ≤ τ from (latest hc h).2 ⟨x,hx,y,hy,rfl⟩)
  apply hs y hy
  change t₀ < t - dist z y / c
  rw [lt_sub_comm,div_lt_iff₀ hc]
  linarith [dist_triangle z x y]

omit [NormedSpace ℝ E] in
theorem bounds {x y O X : E} {R l a b c : ℝ} (hc : 0 < c)
    (hR : dist X O = R) (hx : dist x X ≤ b) (hy : dist y O ≤ l+a) :
    (R-l-a-b)/c ≤ dist x y/c ∧ dist x y/c ≤ (R+l+a+b)/c := by
  have hu := dist_triangle x X y
  have hv := dist_triangle X O y
  have hw := dist_triangle X x O
  have hz := dist_triangle x y O
  rw [dist_comm O y] at hv
  rw [dist_comm X x] at hw
  exact ⟨div_le_div_of_nonneg_right (by linarith) hc.le,
    div_le_div_of_nonneg_right (by linarith) hc.le⟩

end TriOctagon.Receiver
