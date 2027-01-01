import Calibration
import Signed

/-! A signed segment in the actual Fourier coordinates. The ruler and
transfer law are held fixed. Only the initial state is prepared here. -/
noncomputable section
namespace TriOctagon.VesicaAxis
open Readouts Native Magnetic Native309 VesicaOrigins Calibration309

def raw (t : ℝ) : Triad := fun i => input i + (t:ℂ)*input 1/2
def scale (t : ℝ) : ℝ := 2 / Real.sqrt (4+t^2)
def launch (t : ℝ) : Triad := resize (scale t) (raw t)
def score (t : ℝ) : ℝ := 2*(2+t^2)/(3*(4+t^2)^2)
def ratio (t : ℝ) : ℝ := 3*(4+t^2)^2/(400*(2+t^2))

theorem at_center : launch 0 = input := by
  have h : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  funext i
  norm_num [launch,resize,scale,raw,h]

theorem at_base (i : ZMod 3) :
    launch 1 i = (2 * input i + input 1) / (Real.sqrt 5 : ℂ) := by
  norm_num [launch,resize,scale,raw]
  ring

theorem recenter (t : ℝ) :
    raw t = view input (Graph.mean input + (-(t:ℂ)*input 1/2)) := by
  funext i
  simp [Graph.mean, input_sum, view, raw]
  ring

theorem norm_shift (t : ℝ) : Complex.normSq (-(t:ℂ)*input 1/2) = t^2/4 := by
  rw [Complex.normSq_eq_norm_sq]
  norm_num [norm_div,norm_mul,input_unit,div_pow]

theorem power_raw (t : ℝ) : intensity (raw t) = 3 + 3*(t^2/4) := by
  have p : view input (Graph.mean input) = input := by
    funext i; simp [view,Graph.mean,input_sum]
  rw [recenter,VesicaSigned.inertia,p,silent.2.2,norm_shift]

theorem power (t : ℝ) : intensity (launch t) = 3 := by
  rw [launch,intensity_units,power_raw,scale,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem moment (t : ℝ) : Complex.normSq (bilinear (raw t)) = 9 * (t^2/4)^2 := by
  have b := (saturation input (by rw [silent.2.2];norm_num)).mp entrance
  have d : delta input = 0 := by simp [delta,Graph.mean,input_sum,b]
  rw [recenter,complete,add_sub_cancel_left,d,sub_zero,map_mul,map_pow,norm_shift]
  norm_num

theorem area_raw (t : ℝ) : areaMean (raw t) = score t := by
  have a := gram_bilinear (raw t)
  rw [moment,power_raw] at a
  have b : chiralSq (raw t) = 9*(2+t^2)/8 := by linarith only [a]
  rw [areaMean,b,power_raw,score]
  field_simp
  ring

theorem area_launch (t : ℝ) : areaMean (launch t) = score t := by
  rw [launch, area_units _ (by unfold scale;positivity) (by rw [power_raw];positivity),area_raw]

theorem deficit (t : ℝ) : 1/12 - score t = t^4/(12*(4+t^2)^2) := by
  unfold score
  field_simp
  ring

theorem read (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) (t : ℝ) :
    response (1/20) g l w (launch t) h / areaMean (launch t) = ratio t := by
  rw [all_edges _ _ _ _ _ _ (by rw [power];norm_num) hh,area_launch,score,ratio]
  field_simp
  ring

theorem change (s t : ℝ) : ratio t - ratio s =
    3*(t^2-s^2)*(s^2*t^2+2*(s^2+t^2))/(400*(s^2+2)*(t^2+2)) := by
  unfold ratio
  field_simp
  ring

theorem increasing : StrictMonoOn ratio (Set.Ici 0) := by
  intro s hs t _ h
  have a : 0 ≤ s := hs
  have b : 0 < t := lt_of_le_of_lt a h
  have d : 0 < t^2-s^2 := by nlinarith
  rw [← sub_pos,change]
  positivity

theorem landmarks :
    ratio 0 = 3/50 ∧ ratio 1 = 1/16 ∧ ratio (2/3) = 2/33 ∧ score (2/3) = 33/400 := by
  norm_num [ratio,score]

theorem range_iff (q : ℝ) :
    (∃! t, t ∈ Set.Icc (0:ℝ) 1 ∧ ratio t = q) ↔ 3/50 ≤ q ∧ q ≤ 1/16 := by
  rw [← landmarks.1,← landmarks.2.1]
  constructor
  · rintro ⟨t,⟨⟨a,b⟩,rfl⟩,_⟩
    exact ⟨increasing.monotoneOn (show (0:ℝ) ≤ 0 from le_rfl) a a, increasing.monotoneOn a (show (0:ℝ) ≤ 1 by norm_num) b⟩
  · intro h
    have c : Continuous ratio := by unfold ratio; fun_prop (disch := intros; positivity)
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) c.continuousOn h
    exact ⟨t,⟨ht,e⟩,fun s hs => increasing.injOn hs.1.1 ht.1 (hs.2.trans e.symm)⟩

end TriOctagon.VesicaAxis
