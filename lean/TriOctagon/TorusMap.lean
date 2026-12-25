module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! Cylindrical coordinates for the active upper-torus remapping. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Fading

abbrev Point := ℂ × ℝ
def mer (p : Point) : ℂ := ⟨p.2,‖p.1‖⟩
def length (p : Point) := ‖mer p‖
def dir (z : ℂ) := z / (‖z‖:ℂ)
def tube (w : ℂ) : ℂ := ⟨(dir w).im/2,1+(dir w).re/2⟩
def make (w a : ℂ) : Point := (w.im • a,w.re)
def remap (p : Point) := make (tube (mer p)) (dir p.1)
def On (p : Point) : Prop := 1/2 ≤ ‖p.1‖ ∧ length p ≤ 3/2
def radius : ℝ := (3+Real.sqrt 3)/4
def height : ℝ := Real.sqrt (Real.sqrt 3/2)/2
def target : ℂ := ⟨height,radius⟩

theorem sq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem length_sq (p : Point) : length p ^2 = p.2^2 + ‖p.1‖^2 := sq (mer p)

theorem radial_le (p : Point) : ‖p.1‖ ≤ length p := by
  have hp : 0 ≤ length p := norm_nonneg _
  nlinarith [length_sq p,sq_nonneg p.2]

theorem unit {z : ℂ} (h : 0 < ‖z‖) : ‖dir z‖ = 1 := by
  rw [dir,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self h.ne']

theorem rebuild {z : ℂ} (h : 0 < ‖z‖) : ‖z‖ • dir z = z := by
  rw [Complex.real_smul,dir,mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

theorem scaled_dir {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : ‖a‖ = 1) :
    dir (r • a) = a := by
  rw [dir,norm_smul,ha,mul_one,Real.norm_eq_abs,abs_of_pos hr,Complex.real_smul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

theorem mer_make {w a : ℂ} (hw : 0 ≤ w.im) (ha : ‖a‖ = 1) : mer (make w a) = w := by
  apply Complex.ext <;> simp [make,mer,ha,Real.norm_eq_abs,abs_of_nonneg hw]

theorem tube_bounds {w : ℂ} (hw : 0 < ‖w‖) :
    1/2 ≤ (tube w).im ∧ ‖tube w‖ ≤ 3/2 := by
  have h := sq (dir w)
  rw [unit hw] at h
  have hl : -1 ≤ (dir w).re := by nlinarith [sq_nonneg (dir w).im]
  have hu : (dir w).re ≤ 1 := by nlinarith [sq_nonneg (dir w).im]
  have he := sq (tube w)
  unfold tube at *
  dsimp only at he ⊢
  constructor <;> nlinarith

theorem remap_props {p : Point} (hp : 0 < ‖p.1‖) :
    On (remap p) ∧ mer (remap p) = tube (mer p) ∧ dir (remap p).1 = dir p.1 := by
  have hn : 0 < ‖mer p‖ := hp.trans_le (radial_le p)
  obtain ⟨hl,hu⟩ := tube_bounds hn
  have ht : 0 < (tube (mer p)).im := by linarith
  have he : mer (remap p) = tube (mer p) := mer_make ht.le (unit hp)
  exact ⟨⟨by change 1/2 ≤ (mer (remap p)).im; rwa [he],by rwa [length,he]⟩,
    he,scaled_dir ht (unit hp)⟩

private theorem expand (r s : ℝ) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖r • u - s • v‖^2 = (r-s)^2 + r*s*‖u-v‖^2 := by
  have ha := sq u
  have hb := sq v
  rw [hu] at ha
  rw [hv] at hb
  simp [sq,Complex.real_smul]
  linear_combination (r*s-r^2)*ha + (r*s-s^2)*hb

theorem dir_distance {x y : ℂ} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖*‖y‖*‖dir x-dir y‖^2 ≤ ‖x-y‖^2 := by
  have he := expand ‖x‖ ‖y‖ _ _ (unit hx) (unit hy)
  rw [rebuild hx,rebuild hy] at he
  exact he.symm ▸ le_add_of_nonneg_left (sq_nonneg _)

theorem limit_circle : 1 ≤ ‖target‖ ∧ tube target = target := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg (3:ℝ)
  have hr : 1 ≤ radius := by unfold radius; nlinarith
  have hz : 0 < height := by unfold height; positivity
  have hs : height^2 = Real.sqrt 3 / 8 := by
    rw [height,div_pow,Real.sq_sqrt (by positivity)]
    ring
  have he : radius*(radius-1) = height^2 := by rw [hs,radius]; linarith
  have hq : ‖target‖^2 = height^2 + radius^2 := sq target
  have hn : 1 ≤ ‖target‖ := by nlinarith [norm_nonneg target]
  have hd : 2*height*‖target‖ = radius := by
    apply (sq_eq_sq₀ (by positivity) (by linarith)).mp
    rw [mul_pow,mul_pow,hq,hs,radius]
    linear_combination (Real.sqrt 3 + 6)/32 * h3
  have hl : ‖target‖ ≠ 0 := by linarith
  refine ⟨hn,?_⟩
  apply Complex.ext <;> simp only [tube,dir,Complex.div_ofReal_re,Complex.div_ofReal_im]
  · change radius / ‖target‖ / 2 = height
    field_simp
    linarith
  · change 1 + height / ‖target‖ / 2 = radius
    field_simp
    apply mul_left_cancel₀ hz.ne'
    linear_combination -he - (radius-1)*hd

theorem contraction {w : ℂ} (hw : 2/5 ≤ ‖w‖) :
    ‖tube w - target‖ ≤ (4/5)*‖w-target‖ := by
  have hd := dir_distance (show 0 < ‖w‖ by linarith)
    (show 0 < ‖target‖ by linarith [limit_circle.1])
  have he : ‖tube w - target‖^2 = ‖dir w - dir target‖^2/4 := by
    conv_lhs => rw [← limit_circle.2]
    simp [sq,tube]
    ring
  have hm : 2/5 ≤ ‖w‖*‖target‖ := by nlinarith [limit_circle.1]
  have hb := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖dir w-dir target‖)
  nlinarith [norm_nonneg (w-target),sq_nonneg ‖w-target‖]

end TriOctagon.Fading
