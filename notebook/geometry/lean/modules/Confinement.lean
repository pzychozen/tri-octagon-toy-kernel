import Axis

/-! Exact range of forward-invariant closed coordinate balls for Paper G.
The phase strength is unrestricted. -/
noncomputable section
namespace TriOctagon.MirrorConfinement
open Native Readouts Alternating

def largest : ℝ := 635310346037241/100000000000000
def critical : ℝ := Real.sqrt ((12+largest)/3)
def cutoff : ℝ := critical^3/6
def inside (R : ℝ) (x : Triad) : Prop := ∀ j, ‖x j‖ ≤ R
def stable (p : Model) (R : ℝ) : Prop := ∀ x, inside R x → inside R (F p x)

theorem critical_sq : 3*critical^2 = 12+largest := by
  rw [critical, Real.sq_sqrt (by unfold largest; positivity)]
  ring

theorem critical_pos : 0 < critical := by unfold critical largest; positivity

theorem cutoff_below_three : cutoff ≤ 3 := by
  have h := critical_sq
  unfold largest at h
  have j : critical ≤ 5/2 := by nlinarith
  have i : critical^2 ≤ 25/4 := by linarith only [h]
  unfold cutoff
  nlinarith only [mul_le_mul j i (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 5/2)]

theorem well_bounds (u : Wells 3) (m μ : ℝ) (j : ZMod 3) :
    1 ≤ (paper u m μ).k j ∧ (paper u m μ).k j ≤ largest := by
  unfold paper largest
  dsimp
  split_ifs <;> norm_num

theorem local_max {k r : ℝ} (hk : k ≤ largest) (hr : 0 ≤ r) :
    (12+k-r^2)*r ≤ 2*critical^3 := by
  have h := mul_nonneg (sq_nonneg (critical-r)) (show 0 ≤ r+2*critical by
    linarith only [hr,critical_pos])
  nlinarith only [h, mul_le_mul_of_nonneg_right hk hr,
    congrArg (fun t : ℝ => t*r) critical_sq]

theorem radial {k r R : ℝ} (hk : 1 ≤ k ∧ k ≤ largest) (hr : 0 ≤ r)
    (hb : r ≤ R) (lo : cutoff ≤ R) (hi : R ≤ 5) :
    |(12+k-r^2)/20| * r ≤ 3*R/5 := by
  rw [show |(12+k-r^2)/20| * r = |(12+k-r^2)/20*r| by rw [abs_mul,abs_of_nonneg hr], abs_le]
  have a : r^2 ≤ 25 := by nlinarith
  have b : -12 ≤ 12+k-r^2 := by linarith only [a,hk.1]
  unfold cutoff at lo
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right b hr,hb]
  · linarith only [lo,local_max hk.2 hr]

theorem amplitude (k : Wells 3) (x : Triad) (j : ZMod 3) :
    pre (1/20) (1/5) k x j =
      (((12+k j-‖x j‖^2)/20 : ℝ) : ℂ) * x j + (x (j-1)+x (j+1))/5 := by
  unfold pre lap
  push_cast
  ring

theorem forward (u : Wells 3) (m μ R : ℝ) (lo : cutoff ≤ R) (hi : R ≤ 5) :
    stable (paper u m μ) R := by
  intro x hx j
  rw [F,norm_step]
  change ‖pre (1/20) (1/5) (paper u m μ).k x j‖ ≤ R
  rw [amplitude]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div]
  norm_num
  linarith only [radial (well_bounds u m μ j) (norm_nonneg _) (hx j) lo hi,
    norm_add_le (x (j-1)) (x (j+1)), hx (j-1), hx (j+1)]

def probe (j : ZMod 3) (a b : ℝ) : Triad := fun i => if i = j then a else b

theorem test {u : Wells 3} {m μ R : ℝ} (s : stable (paper u m μ) R)
    (j : ZMod 3) (a b : ℝ) (a0 : 0 ≤ a) (ha : a ≤ R) (hb : |b| ≤ R) :
    |((12+(paper u m μ).k j-a^2)*a+8*b)/20| ≤ R := by
  have ok : inside R (probe j a b) := by
    intro i
    unfold probe
    split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg a0,ha,hb]
  have h := s _ ok j
  rw [F,norm_step] at h
  have minus : j-1 ≠ j := by simp
  have plus : j+1 ≠ j := by simp
  let k := (paper u m μ).k
  have e : pre (1/20) (1/5) k (probe j a b) j =
      ((((12+k j-a^2)*a+8*b)/20 : ℝ) : ℂ) := by
    rw [amplitude]
    simp [probe,minus,plus,Real.norm_eq_abs,abs_of_nonneg a0]
    ring
  change ‖pre (1/20) (1/5) k (probe j a b) j‖ ≤ R at h
  rw [e,Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem sharp_upper {u : Wells 3} {m μ R : ℝ} (s : stable (paper u m μ) R)
    (hr : 0 < R) : R ≤ 5 := by
  have t := (abs_le.mp (test s 0 R (-R) hr.le le_rfl (by simp [abs_of_pos hr]))).1
  rw [show (paper u m μ).k 0 = 1 by rfl] at t
  by_contra! b
  have e : 0 < R^2-25 := by nlinarith
  nlinarith only [t,mul_pos hr e]

theorem sharp_lower {u : Wells 3} {m μ R : ℝ} (s : stable (paper u m μ) R)
    (hr : 0 < R) : cutoff ≤ R := by
  have ev : (paper u m μ).k 2 = largest := by
    have hz : (2:ZMod 3) ≠ 0 := by decide
    have ho : (2:ZMod 3) ≠ 1 := by decide
    simp [paper,largest,hz,ho]
  have e (a : ℝ) (h : 0 ≤ a) (g : a ≤ R) : (12+largest-a^2)*a ≤ 12*R := by
    have w := (abs_le.mp (test s 2 a R h g (by rw [abs_of_pos hr]))).2
    rw [ev] at w
    linarith only [w]
  have b : critical ≤ R := by
    by_contra! t
    have big : R^2 < largest := by
      have f : R^2 < critical^2 := by nlinarith
      linarith only [critical_sq,f,show (6:ℝ) < largest by unfold largest;norm_num]
    nlinarith only [e R hr.le le_rfl,mul_pos hr (sub_pos.mpr big)]
  unfold cutoff
  nlinarith only [e critical critical_pos.le b,
    congrArg (fun t : ℝ => t*critical) critical_sq]

theorem all_radii (u : Wells 3) (m μ R : ℝ) (hr : 0 < R) :
    stable (paper u m μ) R ↔ cutoff ≤ R ∧ R ≤ 5 :=
  ⟨fun s => ⟨sharp_lower s hr,sharp_upper s hr⟩,fun h => forward u m μ R h.1 h.2⟩

#print axioms all_radii

theorem preserve (u : Wells 3) (m μ R : ℝ) (lo : cutoff ≤ R) (hi : R ≤ 5)
    (x : Triad) (h : inside R x) (n : ℕ) :
    inside R ((F (paper u m μ))^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact forward u m μ R lo hi _ ih

theorem small_power (x : Triad) (h : intensity x ≤ 9) : inside 3 x := by
  intro j
  have a : Complex.normSq (x j) ≤ 9 := by
    unfold intensity at h
    have p := Complex.normSq_nonneg (x 0)
    have q := Complex.normSq_nonneg (x 1)
    have r := Complex.normSq_nonneg (x 2)
    have t : j=0 ∨ j=1 ∨ j=2 := by revert j; decide
    rcases t with rfl|rfl|rfl <;> linarith
  rw [Complex.normSq_eq_norm_sq] at a
  nlinarith

theorem energy (u : Wells 3) (m μ : ℝ) (x : Triad) (h : intensity x ≤ 9) (n : ℕ) :
    intensity ((F (paper u m μ))^[n] x) ≤ 27 := by
  have b := preserve u m μ 3 cutoff_below_three (by norm_num) x (small_power x h) n
  have t (j : ZMod 3) : Complex.normSq ((F (paper u m μ))^[n] x j) ≤ 9 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [b j, norm_nonneg ((F (paper u m μ))^[n] x j)]
  unfold intensity
  linarith only [t 0,t 1,t 2]

theorem segment (u : Wells 3) (m μ t : ℝ) (n : ℕ) :
    intensity ((F (paper u m μ))^[n] (VesicaAxis.launch t)) ≤ 27 :=
  energy u m μ _ (by rw [VesicaAxis.power]; norm_num) n

/-- One coordinate alone separates a remote point from every iterate,
even after any allowed common rotation of the observed state. -/
theorem excluded (u : Wells 3) (m μ : ℝ) (x : Triad) (h : inside 5 x) (n : ℕ)
    (z : Triad) (j : ZMod 3) (hz : 5 < ‖z j‖) (q : ℂ) (hq : ‖q‖ = 1) :
    0 < ‖z j‖ - 5 ∧ ‖z j‖ - 5 ≤ ‖z j - q*((F (paper u m μ))^[n] x j)‖ := by
  have a := preserve u m μ 5 (by linarith only [cutoff_below_three]) le_rfl x h n j
  have b := norm_sub_norm_le (z j) (q*((F (paper u m μ))^[n] x j))
  rw [norm_mul,hq,one_mul] at b
  exact ⟨by linarith,by linarith⟩

#print axioms segment
#print axioms excluded

end TriOctagon.MirrorConfinement
