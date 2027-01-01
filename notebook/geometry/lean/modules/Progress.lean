import Compass
import Confinement
/-! Common progress for each term preserves the shape path.
The signed determinant limits what unequal site clocks can do. -/
noncomputable section
namespace TriOctagon.Progress
open Native Readouts VesicaOrigins OriginParity

def stretch (r s : ℝ) := 1+3*(r-s)/5
def phase (r s : ℝ) := r/stretch r s
def chord (z p : Triad) (t : ℝ) : Triad := fun j => z j + (t:ℂ)*(p j-z j)

theorem bounds {r s : ℝ} (hr : r ∈ arc) (hs : s ∈ arc) :
    2/5 ≤ stretch r s ∧ phase r s ∈ arc := by
  have lo : 2/5 ≤ stretch r s := by unfold stretch; linarith [hr.1,hs.2]
  have pos : 0 < stretch r s := by linarith
  refine ⟨lo,div_nonneg hr.1 pos.le,(div_le_iff₀ pos).mpr ?_⟩
  unfold stretch; linarith [hr.2,hs.2]

theorem ends : phase 0 0 = 0 ∧ phase 1 1 = 1 := by norm_num [phase,stretch]

theorem progress_cont : ContinuousOn (fun v : ℝ × ℝ => phase v.1 v.2) (arc ×ˢ arc) := by
  have sc : Continuous (fun v : ℝ × ℝ => stretch v.1 v.2) := by unfold stretch; fun_prop
  exact continuous_fst.continuousOn.div sc.continuousOn
    (fun _ h => ne_of_gt (lt_of_lt_of_le (by norm_num) (bounds h.1 h.2).1))

theorem project (k : Wells 3) (z : Triad) {r s : ℝ} (hr : r ∈ arc) (hs : s ∈ arc) :
    pre (r/20) (s/5) k z =
    move (chord z (pre (1/20) (1/5) k z) (phase r s))
      (stretch r s) (((s:ℂ)-r)/5*Graph.total z) := by
  have h : (stretch r s:ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_of_lt_of_le (by norm_num) (bounds hr hs).1)
  funext j
  simp only [move,chord,pre,phase,Graph.lap_total,Complex.ofReal_div]
  push_cast
  field_simp
  unfold stretch
  push_cast
  ring

theorem same_shape (k : Wells 3) (z : Triad) {r s : ℝ} (hr : r ∈ arc) (hs : s ∈ arc) :
    OriginParity.shape (pre (r/20) (s/5) k z) =
    OriginParity.shape (chord z (pre (1/20) (1/5) k z) (phase r s)) := by
  rw [project k z hr hs,shape_cov]
  exact_mod_cast ne_of_gt (lt_of_lt_of_le (by norm_num) (bounds hr hs).1)

theorem kick_sector (x a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re)
    (e : x^2 * b = a) : x.re ≠ 0 := by
  intro h
  have r := congrArg Complex.re e
  norm_num [sq,h] at r
  nlinarith [mul_nonneg (mul_self_nonneg x.im) hb.le]

theorem kick_positive {f : ℝ → ℂ} (c : ContinuousOn f arc) (ini : f 0 = 1)
    (reg : ∀ t ∈ arc, (f t).re ≠ 0) : 0 < (f 1).re := by
  by_contra! bad
  obtain ⟨t,h,e⟩ := intermediate_value_Icc' zero_le_one (Complex.continuous_re.comp_continuousOn c)
    (show (0:ℝ) ∈ Set.Icc (f 1).re (f 0).re by rw [ini]; exact ⟨bad,zero_le_one⟩)
  exact reg t h e

def det (x y : ℂ) := x.re*y.im - x.im*y.re

theorem linear_det {a b u v w : ℂ} {r s t : ℝ}
    (endpt : b = u+v+w)
    (hit : a+(r:ℂ)*u+s*v+t*w=0) :
    det b u + det b v + det b w = 0 ∧
    det a b = r*det b u + s*det b v + t*det b w := by
  have e : a = -((r:ℂ)*u+s*v+t*w) := by linear_combination hit
  rw [e,endpt]
  simp [det]
  constructor <;> ring

theorem box {u l h d : ℝ} (low : l ≤ u) (hi : u ≤ h) :
    (2*u-l-h)*d ≤ (h-l)*|d| := by
  rcases le_total 0 d with e|e
  · rw [abs_of_nonneg e]; nlinarith
  · rw [abs_of_nonpos e]; nlinarith

theorem skew_bound {l h r s t x y z : ℝ} (sum : x+y+z=0)
    (a : r ∈ Set.Icc l h) (b : s ∈ Set.Icc l h) (c : t ∈ Set.Icc l h) :
    2*|r*x+s*y+t*z| ≤ (h-l)*(|x|+|y|+|z|) := by
  have bound (u v w : ℝ) (e : u+v+w=0) :
      2*(r*u+s*v+t*w) ≤ (h-l)*(|u|+|v|+|w|) := by
    linarith only [box (d:=u) a.1 a.2,box (d:=v) b.1 b.2,box (d:=w) c.1 c.2,
      congrArg (fun k => (l+h)*k) e]
  rcases le_total 0 (r*x+s*y+t*z) with pos|neg
  · rw [abs_of_nonneg pos]; exact bound _ _ _ sum
  · rw [abs_of_nonpos neg]
    have e := bound (-x) (-y) (-z) (by linarith)
    simp only [abs_neg] at e
    linarith only [e]

theorem merger_cost {a b u v w : ℂ} {r s t l h : ℝ} (endpt : b=u+v+w)
    (ra : r ∈ Set.Icc l h) (sa : s ∈ Set.Icc l h) (ta : t ∈ Set.Icc l h)
    (hit : a+(r:ℂ)*u+s*v+t*w=0) :
    2*|det a b| ≤ (h-l)*(|det b u|+|det b v|+|det b w|) := by
  obtain ⟨sum,eq⟩ := linear_det endpt hit
  rw [eq]
  exact skew_bound sum ra sa ta

end TriOctagon.Progress
