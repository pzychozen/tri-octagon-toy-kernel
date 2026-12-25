module

public import TriOctagon.ChiralStep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform signs on the paper's two independent closed Cartesian products.
All decimal endpoints are exact rationals. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Central
open scoped Real

def Λ (l : ℝ) := 0.16999999 ≤ l ∧ l ≤ 0.17000001
def phase3 (u v : ℝ) := (1.214 ≤ u ∧ u ≤ 1.223) ∧ (0.0404 ≤ v ∧ v ≤ 0.0447)
def phase4 (u v : ℝ) := (0.587 ≤ u ∧ u ≤ 0.614) ∧ (0.020 ≤ v ∧ v ≤ 0.038)
def radii3 (r s t : ℝ) :=
  (0.140 ≤ r ∧ r ≤ 0.144) ∧ (0.284 ≤ s ∧ s ≤ 0.289) ∧ (0.362 ≤ t ∧ t ≤ 0.369)
def radii4 (r s t : ℝ) :=
  (0.174 ≤ r ∧ r ≤ 0.181) ∧ (0.328 ≤ s ∧ s ≤ 0.335) ∧ (0.415 ≤ t ∧ t ≤ 0.424)

private theorem prod {x y xl xu yl yu : ℝ} (hx : xl ≤ x ∧ x ≤ xu) (hy : yl ≤ y ∧ y ≤ yu)
    (hl : 0 ≤ xl) (hr : 0 ≤ yl) : xl*yl ≤ x*y ∧ x*y ≤ xu*yu :=
  ⟨mul_le_mul hx.1 hy.1 hr (hl.trans hx.1),
    mul_le_mul hx.2 hy.2 (hr.trans hy.1) ((hl.trans hx.1).trans hx.2)⟩

private theorem sine_floor {x a : ℝ} (ha : 0 < a) (hl : a ≤ x) (hu : x ≤ π/2) :
    a-a^3/6 < Real.sin x :=
  (Real.sin_gt_sub_cube ha).trans_le (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) hu hl)

private theorem short_sine {v : ℝ} (hv : 0 < v) (hu : v ≤ 0.045) :
    1.498*v ≤ Real.sin (3*v/2) ∧ Real.sin (3*v/2) ≤ 1.5*v := by
  have he : v^2 ≤ 0.045^2 := by nlinarith
  have hl := Real.sin_gt_sub_cube (show 0 < 3*v/2 by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_right he hv.le]
  · linarith [Real.sin_le (show 0 ≤ 3*v/2 by linarith)]

private theorem short_cosine {v : ℝ} (hv : 0 < v) (hu : v ≤ 0.045) :
    0.9977 ≤ Real.cos (3*v/2) ∧ Real.cos (3*v/2) ≤ 1 := by
  exact ⟨by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=3*v/2)],Real.cos_le_one _⟩

private theorem post_v_range {u v l d : ℝ} (hl : Λ l) (hv : 0 < v) (hu : v ≤ 0.045)
    (hd : 0 ≤ d) (hg : d ≤ Real.cos (3*mean u v)+2*Real.cos (3*v/2) ∧
      Real.cos (3*mean u v)+2*Real.cos (3*v/2) ≤ 1.9) :
    0 < postV u v l ∧ postV u v l ≤ (1-2*0.16999999*1.498*d)*v := by
  have hf := prod (prod (show 0.16999999 ≤ l ∧ l ≤ 0.17000001 from hl)
    (short_sine hv hu) (by norm_num) (by positivity)) hg (by positivity) hd
  unfold postV
  constructor <;> linarith only [hf.1,hf.2,hv]

theorem third_angles {u v l : ℝ} (hp : phase3 u v) (hl : Λ l) :
    (1.492 ≤ postU u v l ∧ postU u v l ≤ π/2) ∧
    (1.504 ≤ postU u v l+postV u v l ∧ postU u v l+postV u v l ≤ π/2) := by
  obtain ⟨⟨hu1,hu2⟩,⟨hv1,hv2⟩⟩ := hp
  have hv : 0 < v := by linarith
  have hs : v ≤ 0.045 := by linarith
  have hc := short_cosine hv hs
  have hm : 1.2342 ≤ mean u v ∧ mean u v ≤ 1.24535 := by unfold mean; constructor <;> linarith
  let x := 3*mean u v-π
  have hx : 0.561 ≤ x ∧ x ≤ 0.595 := by
    unfold x
    constructor <;> linarith only [hm.1,hm.2,Real.pi_gt_d4,Real.pi_lt_d4]
  have he : 0.531 ≤ -Real.sin (3*mean u v) ∧ -Real.sin (3*mean u v) ≤ 0.595 := by
    have hz : Real.sin x = -Real.sin (3*mean u v) := by unfold x; rw [Real.sin_sub_pi]
    rw [← hz]
    constructor
    · linarith only [sine_floor (by norm_num) hx.1 (by linarith [hx.2,Real.pi_gt_three])]
    · linarith only [Real.sin_le (show 0 ≤ x by linarith [hx.1]),hx.2]
  have hg : -1 ≤ Real.cos (3*mean u v) ∧ Real.cos (3*mean u v) ≤ -0.1 := by
    rw [show 3*mean u v = x+π by unfold x; ring,Real.cos_add_pi]
    exact ⟨neg_le_neg (Real.cos_le_one _),by
      nlinarith only [hx.1,hx.2,Real.one_sub_sq_div_two_le_cos (x:=x)]⟩
  have hz := post_v_range (u:=u) (d:=0.9954) hl hv hs (by norm_num)
    (by constructor <;> linarith only [hc.1,hc.2,hg.1,hg.2])
  have hv' : postV u v l ≤ 0.5*v := by linarith only [hv,hz.2]
  have hf := prod (prod (show 0.16999999 ≤ l ∧ l ≤ 0.17000001 from hl)
    he (by norm_num) (by norm_num)) hc (by norm_num) (by norm_num)
  unfold postU postMean
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [hf.1,hf.2,hv',hz.1,hm.1,hm.2,hv2,Real.pi_gt_d4]

theorem fourth_angles {u v l : ℝ} (hp : phase4 u v) (hl : Λ l) :
    (0 < postU u v l ∧ postU u v l ≤ 0.152) ∧
    (0 < postU u v l+postV u v l ∧ postU u v l+postV u v l ≤ 0.155) ∧
    0 < postV u v l ∧ postV u v l ≤ 0.151*v := by
  obtain ⟨⟨hu1,hu2⟩,⟨hv1,hv2⟩⟩ := hp
  have hv : 0 < v := by linarith
  have hs : v ≤ 0.045 := by linarith
  have hc : 0.9983 ≤ Real.cos (3*v/2) ∧ Real.cos (3*v/2) ≤ 1 :=
    ⟨by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=3*v/2)],Real.cos_le_one _⟩
  have hm : 0.597 ≤ mean u v ∧ mean u v ≤ 0.633 := by unfold mean; constructor <;> linarith
  let x := 3*mean u v-π/2
  have hx : 0 ≤ x ∧ x ≤ 0.329 := by
    unfold x
    constructor <;> linarith only [hm.1,hm.2,Real.pi_gt_d4,Real.pi_lt_d4]
  have he : 0.945 ≤ Real.sin (3*mean u v) ∧ Real.sin (3*mean u v) ≤ 1 := by
    rw [show 3*mean u v = x+π/2 by unfold x; ring,Real.sin_add_pi_div_two]
    exact ⟨by nlinarith only [hx.1,hx.2,Real.one_sub_sq_div_two_le_cos (x:=x)],Real.cos_le_one _⟩
  have hg : -0.329 ≤ Real.cos (3*mean u v) ∧ Real.cos (3*mean u v) ≤ -0.1 := by
    rw [show 3*mean u v = x+π/2 by unfold x; ring,Real.cos_add_pi_div_two]
    have hsx : 0.2 ≤ x := by unfold x; linarith only [hm.1,Real.pi_lt_d4]
    exact ⟨neg_le_neg ((Real.sin_le hx.1).trans hx.2),by
      linarith only [sine_floor (by norm_num) hsx (by linarith [hx.2,Real.pi_gt_three])]⟩
  have hz := post_v_range (u:=u) (d:=1.6676) hl hv hs (by norm_num)
    (by constructor <;> linarith only [hc.1,hc.2,hg.1,hg.2])
  have hv' : postV u v l ≤ 0.151*v := by linarith only [hv,hz.2]
  have hf := prod (prod (show 0.16999999 ≤ l ∧ l ≤ 0.17000001 from hl)
    he (by norm_num) (by norm_num)) hc (by norm_num) (by norm_num)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,hz.1,hv'⟩ <;> unfold postU postMean <;>
    linarith only [hf.1,hf.2,hv',hz.1,hm.1,hm.2,hv2]

private theorem cos_floor {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hl : x+a ≤ π/2) :
    a-a^3/6 < Real.cos x := by
  rw [← Real.sin_pi_div_two_sub]
  exact sine_floor ha (by linarith) (by linarith)

private theorem cos_ceiling {x a : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ π/2) :
    0 ≤ Real.cos x ∧ Real.cos x ≤ π/2-a := by
  rw [← Real.sin_pi_div_two_sub]
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]),
    (Real.sin_le (by linarith)).trans (by linarith)⟩

theorem third_terms {u v l : ℝ} (hp : phase3 u v) (hl : Λ l) :
    0.1 < diff u (postU u v l) ∧ -0.002 < diff v (postV u v l) ∧
    0.08 < diff (u+v) (postU u v l+postV u v l) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := third_angles hp hl
  obtain ⟨⟨hu1,hu2⟩,⟨hv1,hv2⟩⟩ := hp
  unfold diff
  refine ⟨?_,?_,?_⟩
  · have hq : 0.340 < Real.cos u := by
      linarith only [cos_floor (x:=u) (a:=0.347) (by linarith) (by norm_num)
        (by linarith [Real.pi_gt_d4])]
    obtain ⟨ha,hb⟩ := cos_ceiling (by norm_num) h1 h2
    have hc : Real.cos (postU u v l) ≤ 0.079 := by linarith only [hb,Real.pi_lt_d4]
    nlinarith only [ha,hc,hq,Real.sin_sq_add_cos_sq u,Real.sin_sq_add_cos_sq (postU u v l)]
  · have hx : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_gt_three])
    have hy : Real.sin v ≤ 0.0447 := (Real.sin_le (by linarith)).trans hv2
    nlinarith only [hx,hy,sq_nonneg (Real.sin (postV u v l))]
  · have hq : 0.298 < Real.cos (u+v) := by
      linarith only [cos_floor (x:=u+v) (a:=0.303) (by linarith) (by norm_num)
        (by linarith [Real.pi_gt_d4])]
    obtain ⟨ha,hb⟩ := cos_ceiling (by norm_num) h3 h4
    have hc : Real.cos (postU u v l+postV u v l) ≤ 0.067 := by linarith only [hb,Real.pi_lt_d4]
    nlinarith only [ha,hc,hq,Real.sin_sq_add_cos_sq (u+v),
      Real.sin_sq_add_cos_sq (postU u v l+postV u v l)]

theorem fourth_terms {u v l : ℝ} (hp : phase4 u v) (hl : Λ l) :
    diff u (postU u v l) < -0.28 ∧ diff v (postV u v l) < -0.00039 ∧
    diff (u+v) (postU u v l+postV u v l) < -0.30 := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ := fourth_angles hp hl
  obtain ⟨⟨hu1,hu2⟩,⟨hv1,hv2⟩⟩ := hp
  unfold diff
  refine ⟨?_,?_,?_⟩
  · have hx : 0.553 < Real.sin u := by
      linarith only [sine_floor (by norm_num) hu1 (by linarith [Real.pi_gt_three])]
    have hy := Real.sin_nonneg_of_nonneg_of_le_pi h1.le (by linarith [Real.pi_gt_three])
    have hz := (Real.sin_le h1.le).trans h2
    nlinarith only [hx,hy,hz]
  · have hv : 0 < v := by linarith
    have hx : 0.99975*v < Real.sin v := by
      have hq : v^2 ≤ 0.038^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hq hv.le,Real.sin_gt_sub_cube hv,hv]
    have hy := Real.sin_nonneg_of_nonneg_of_le_pi h5.le (by linarith [Real.pi_gt_three])
    have hz := (Real.sin_le h5.le).trans h6
    have hs : (0.99975*v)^2 < Real.sin v ^ 2 := by nlinarith only [hx,hv]
    have ht : Real.sin (postV u v l)^2 ≤ (0.151*v)^2 := by nlinarith only [hy,hz,hv]
    nlinarith only [hs,ht,hv1]
  · have hx : 0.5697 < Real.sin (u+v) := by
      linarith only [sine_floor (a:=0.607) (x:=u+v) (by norm_num) (by linarith)
        (by linarith [Real.pi_gt_three])]
    have hy := Real.sin_nonneg_of_nonneg_of_le_pi h3.le (by linarith [Real.pi_gt_three])
    have hz := (Real.sin_le h3.le).trans h4
    nlinarith only [hx,hy,hz]

theorem gain_bound {r s t u v l : ℝ} (hp : phase3 u v) (hl : Λ l)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    0.1*(r*s)^2+0.08*(r*t)^2-0.002*(s*t)^2 < weighted r s t u v l := by
  obtain ⟨hx,hy,hz⟩ := third_terms hp hl
  unfold weighted
  linarith only [mul_lt_mul_of_pos_left hx (show 0 < (r*s)^2 by positivity),
    mul_lt_mul_of_pos_left hy (show 0 < (s*t)^2 by positivity),
    mul_lt_mul_of_pos_left hz (show 0 < (r*t)^2 by positivity)]

theorem loss_bound {r s t u v l : ℝ} (hp : phase4 u v) (hl : Λ l)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    weighted r s t u v l < -0.28*(r*s)^2-0.30*(r*t)^2-0.00039*(s*t)^2 := by
  obtain ⟨hx,hy,hz⟩ := fourth_terms hp hl
  unfold weighted
  linarith only [mul_lt_mul_of_pos_left hx (show 0 < (r*s)^2 by positivity),
    mul_lt_mul_of_pos_left hy (show 0 < (s*t)^2 by positivity),
    mul_lt_mul_of_pos_left hz (show 0 < (r*t)^2 by positivity)]

theorem uniform_gain {r s t u v l : ℝ} (hp : phase3 u v) (hl : Λ l)
    (hm : radii3 r s t) : 0.00034 < weighted r s t u v l := by
  obtain ⟨hr,hs,ht⟩ := hm
  have hx := prod hr hs (by norm_num) (by norm_num)
  have hy := prod hs ht (by norm_num) (by norm_num)
  have hz := prod hr ht (by norm_num) (by norm_num)
  apply lt_trans _ (gain_bound hp hl (by linarith [hr.1]) (by linarith [hs.1]) (by linarith [ht.1]))
  nlinarith only [hx.1,hy.1,hy.2,hz.1]

theorem uniform_loss {r s t u v l : ℝ} (hp : phase4 u v) (hl : Λ l)
    (hm : radii4 r s t) : weighted r s t u v l < -0.00248 := by
  obtain ⟨hr,hs,ht⟩ := hm
  have hx := prod hr hs (by norm_num) (by norm_num)
  have hy := prod hs ht (by norm_num) (by norm_num)
  have hz := prod hr ht (by norm_num) (by norm_num)
  apply lt_trans (loss_bound hp hl (by linarith [hr.1]) (by linarith [hs.1]) (by linarith [ht.1]))
  nlinarith only [hx.1,hy.1,hz.1]

end TriOctagon.Central
