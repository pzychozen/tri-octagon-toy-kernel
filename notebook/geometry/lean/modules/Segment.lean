import Axis
import Tail

/-! Exact membership for the common-scale test anywhere on the segment. -/
noncomputable section
namespace TriOctagon.VesicaSegment
open Readouts Native Native309 SRGClosest SRGFourMarks VesicaAxis VesicaTail
variable {k u v : ℕ}

def slope (k u v : ℕ) : ℝ := ((v:ℝ)-u)/(k+u+v)

theorem window_iff (lt : u < v) :
    (3/50 ≤ slope k u v ∧ slope k u v ≤ 1/16) ↔ window k u v := by
  have pos : 0 < v := by omega
  have p : 0 < (k:ℝ)+u+v := by positivity
  rw [slope, le_div_iff₀ p, div_le_iff₀ p]
  have hs : window k u v ↔
      3*((k:ℝ)+u+v) ≤ 50*(↑(v-u : ℕ) : ℝ) ∧ 16*(↑(v-u : ℕ) : ℝ) ≤ (k:ℝ)+u+v := by
    unfold window; norm_cast
  rw [hs,Nat.cast_sub lt.le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem agrees (hk : 1 < k) (_lt : u < v)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) (t : ℝ) :
    Compare309.Fits k u v (1/20) g l w (VesicaAxis.launch t) h ↔ ratio t = slope k u v := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have a : 0 < areaMean (VesicaAxis.launch t) := by rw [area_launch,score]; positivity
  have d : 0 < (k:ℝ)+u+v := by positivity
  rw [← VesicaAxis.read g l w h hh, slope, div_eq_div_iff a.ne' d.ne', Compare309.Fits]
  unfold Compare309.inner
  have i := inner_formula k u v
  have o := outer_formula k u v
  constructor
  · intro h'
    apply mul_left_cancel₀ kp.ne'
    linear_combination -2*h' + areaMean (VesicaAxis.launch t)*i -
      response (1/20) g l w (VesicaAxis.launch t) h*o
  · intro h'
    linear_combination - (k:ℝ)/2*h' + areaMean (VesicaAxis.launch t)/2*i -
      response (1/20) g l w (VesicaAxis.launch t) h/2*o

theorem segment (hk : 1 < k) (lt : u < v) (f : u*v = k+1)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Closest k u v ∧
      (∃! t, t ∈ Set.Icc (0:ℝ) 1 ∧
          Compare309.Fits k u v (1/20) g l w (VesicaAxis.launch t) h) ↔
    (u,v) ∈ VesicaTail.head ∨ (u = 15 ∧ 397 ≤ v ∧ Nat.Prime v) := by
  simp only [agrees hk lt g l w h hh,range_iff,window_iff lt,classification f lt]

theorem two_steps (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Closest 23 4 6 ∧ Closest 7844 15 523 ∧
    Compare309.Fits 23 4 6 (1/20) g l w (VesicaAxis.launch (2/3)) h ∧
    Compare309.Fits 7844 15 523 (1/20) g l w (VesicaAxis.launch (2/3)) h := by
  refine ⟨duplicate.1,duplicate.2.2.1,?_,?_⟩ <;>
    rw [agrees (by decide) (by decide) g l w h hh,landmarks.2.2.1] <;> norm_num [slope]

theorem no_base (hk : 1 < k) (lt : u < v) (c : Closest k u v)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    ¬ Compare309.Fits k u v (1/20) g l w (VesicaAxis.launch 1) h := by
  have pv : 0 < v := by omega
  rw [agrees hk lt g l w h hh, landmarks.2.1, slope, eq_div_iff (by positivity)]
  intro a
  apply no_upper c lt
  have e : 16*(↑(v-u : ℕ) : ℝ) = (k:ℝ)+u+v := by rw [Nat.cast_sub lt.le]; linarith
  exact_mod_cast e

end TriOctagon.VesicaSegment
