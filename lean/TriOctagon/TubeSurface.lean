module

public import TriOctagon.TubeMap
public import TriOctagon.ReturnClock

/-! Connect the CA04 upper chart to the Cartesian dynamics. The complex
half-angle pole and the clipping test are discharged independently. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Tube
open ReturnBox (Plane)
open ReturnChart (C S chart euler)
open Fading (Point dir mer tube make length remap torque kick delta advance)

def lift (x : Plane) := chart (radius x) (high x) x.2
def force (n : ℕ) := Fading.H (n/10)/320
def read (u : Point) : Plane := (u.2/length u,u.1.im/(‖u.1‖+u.1.re))

theorem direction {w : ℂ} (hp : 0 < ‖w‖+w.re) :
    (dir w).re = C (w.im/(‖w‖+w.re)) ∧ (dir w).im = S (w.im/(‖w‖+w.re)) := by
  have hw : 0 < ‖w‖ := by linarith [Complex.re_le_norm w]
  have he := Fading.sq w
  rw [dir,Complex.div_ofReal_re,Complex.div_ofReal_im,C,S]
  constructor <;> field_simp
  · linear_combination -(‖w‖+w.re)*he
  · linear_combination -w.im*he

theorem remap_lift {u : Point} (hp : 0 < ‖u.1‖+u.1.re) : remap u = lift (read u) := by
  have hw : 0 < ‖u.1‖ := by linarith [Complex.re_le_norm u.1]
  have hl := hw.trans_le (Fading.radial_le u)
  have h₀ : (dir (mer u)).re = u.2/length u := by rw [dir,Complex.div_ofReal_re]; rfl
  have h₁ : (dir (mer u)).im = ‖u.1‖/length u := by rw [dir,Complex.div_ofReal_im]; rfl
  have h₂ : 1-(u.2/length u)^2 = (‖u.1‖/length u)^2 := by
    field_simp
    linear_combination Fading.length_sq u
  have h₃ : Real.sqrt (1-(u.2/length u)^2) = ‖u.1‖/length u := by
    rw [h₂,Real.sqrt_sq (div_pos hw hl).le]
  obtain ⟨hc,hs⟩ := direction hp
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp only [remap,make,tube,lift,chart,radius,high,read,h₀,h₁,h₃,Complex.smul_re,
      Complex.smul_im,smul_eq_mul,hc,hs]

theorem coordinate (n : ℕ) (x : Plane) (hg : Good (force n) x) :
    advance (1/32) n (lift x) = lift (chartStep (force n) x) := by
  let u := lift x + delta (1/32) (lift x) n
  let k := force n
  have hu : u = euler (radius x) (high x) x.2 k := by
    have hh := (ReturnSurface.unclipped (ReturnChart.upper hg.1 x.2) n).2.1
    change lift x + delta (1/32) (lift x) n = lift x + k • torque (lift x)
    rw [delta,show Fading.coefficient (kick (1/32) (lift x) n) = 1 from hh,kick,smul_smul]
    unfold k force
    congr 2
    ring
  have he : ‖u.1‖^2 = a k x^2+b k x^2 := by
    rw [hu]
    exact ReturnChart.norm_plane _ _ _ _
  have hn : ‖u.1‖ = H k x := by rw [H,← he,Real.sqrt_sq (norm_nonneg _)]
  have hr : u.1.re = C x.2 * a k x - S x.2 * b k x := by
    rw [hu]
    exact (ReturnChart.resolve _ _ _ _).1
  have hp : 0 < ‖u.1‖+a k x := by rw [hn]; exact hg.2.1
  have hq : 0 < ‖u.1‖+u.1.re := by rw [hr,hn,← add_sub_assoc]; exact hg.2.2
  obtain ⟨_,hc,hv⟩ := ReturnChart.coordinate_step hg.1 x.2 n hp hq.ne'
  change u.2/length u = d k x / Real.sqrt (‖u.1‖^2 + d k x^2) at hc
  change u.1.im/(‖u.1‖+u.1.re) =
    (x.2+b k x/(‖u.1‖+a k x))/(1-x.2*(b k x/(‖u.1‖+a k x))) at hv
  rw [he] at hc
  rw [hn] at hv
  refine (remap_lift hq).trans (congrArg lift (Prod.ext hc ?_))
  change u.1.im/(‖u.1‖+u.1.re) = _
  rw [hn]
  exact hv

end TriOctagon.Tube
