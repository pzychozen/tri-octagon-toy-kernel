module

public import TriOctagon.CurlDisk

/-!
# GM04 C04. The leading dipole and its uniform centered remainder

The dual Euclidean estimate holds for every unit test direction w.
All distances are measured relative to the source center.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Dipole

open CircleWire CurlDisk Stores NewtonKernel MomentLaw Real Set

def moment (a j : ℝ) := (π*a^2*j) • z
def tensor (n M : V) := (3*dot n M) • n - M
def leading (g j a r : ℝ) (n w : V) :=
  g/(4*π*r^3) * dot (tensor n (moment a j)) w

theorem axial_factor (a j : ℝ) :
    tensor z (moment a j) = 2 • moment a j ∧
    tensor (-z) (moment a j) = 2 • moment a j := by
  have he : dot z (moment a j) = π*a^2*j := by simp [dot,z,moment]
  have hm : dot (-z) (moment a j) = -(π*a^2*j) := by simp [dot,z,moment]
  simp only [tensor,he,hm,two_smul]
  unfold moment
  constructor <;> funext i <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,
    smul_eq_mul] <;> ring

theorem equator {n : V} (hn : dot n z = 0) (a j : ℝ) :
    tensor n (moment a j) = -moment a j := by
  have he : dot n (moment a j) = π*a^2*j * dot n z := by
    simp only [moment,dot,Pi.smul_apply,smul_eq_mul]
    ring
  simp [tensor,he,hn]

variable {r a g : ℝ} {n : V}

theorem distance (hr : 0 < r) (hn : dot n n = 1) : magnitude (r • n) = r := by
  have he : dot (r • n) (r • n) = r^2*dot n n := by
    simp only [dot,Pi.smul_apply,smul_eq_mul]
    ring
  rw [magnitude,he,hn,mul_one,sqrt_sq hr.le]

theorem clearance (ha : 0 < a) (hr : a < r) (hn : dot n n = 1)
    {s : ℝ} (hs : s ∈ Icc 0 a) (θ : ℝ) :
    r-a ≤ magnitude (loc (r • n) s θ) :=
  along (unit_neg _ (unit_E θ)) (ha.trans hr) (distance (ha.trans hr) hn).ge
    (by rw [abs_of_nonneg hs.1]; exact hs.2)

theorem region (ha : 0 < a) (hr : a < r) (hn : dot n n = 1) : Outside (r • n) a := by
  intro s hs θ
  rw [uIcc_of_le ha.le] at hs
  exact (sub_pos.mpr hr).trans_le (clearance ha hr hn hs θ)

theorem center_term (hr : 0 < r) (hn : dot n n = 1) (g j a : ℝ) (w : V) :
    factor g j * (π*a^2*hess (r • n) z w) = leading g j a r n w := by
  have he (v : V) : dot n (v) = dot v n := by unfold dot; ring
  have hm : dot n (moment a j) = π*a^2*j * dot n z := by
    rw [he,moment,Forces.dot_scale,he z]
  have ht : dot (tensor n (moment a j)) w =
      3*dot n (moment a j)*dot n w-π*a^2*j*dot z w := by
    simp only [tensor,moment,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [leading,ht,hm,factor,hess,invR,invR,distance hr hn,Forces.dot_scale,Forces.dot_scale]
  field_simp

theorem remainder (hg : 0 < g) (ha : 0 < a) (hr : a < r) (hn : dot n n = 1)
    (j : ℝ) {w : V} (hw : dot w w = 1) :
    |rotation g j a (r • n) w - leading g j a r n w| ≤ 3*g*|j| * a^4/(2*(r-a)^5) := by
  obtain ⟨hi,he⟩ := field_disk ha (region ha hr hn) g j w
  have hp := sub_pos.mpr hr
  have hs : apart (r • n) a (r-a) := clearance ha hr hn ⟨ha.le,le_rfl⟩
  have hb := Translation.centered circle ha hp basis.2.2 hw
    (fun _ h θ => clearance ha hr hn h θ) hi
  rw [CircleWire.curl hp hs,he,← center_term (ha.trans hr) hn,← mul_sub,abs_mul,factor,
    abs_div,abs_mul,abs_of_pos hg,abs_of_pos (by positivity : 0 < 4*π)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by field_simp; ring)

theorem far_field (hg : 0 < g) (ha : 0 < a) (hr : 2*a ≤ r) (hn : dot n n = 1)
    (j : ℝ) {w : V} (hw : dot w w = 1) :
    |rotation g j a (r • n) w - leading g j a r n w| ≤ 48*g*|j| * a^4/r^5 := by
  have hp : 0 < r := by linarith
  refine (remainder hg ha (by linarith : a < r) hn j hw).trans ?_
  have hd : 2*(r/2)^5 ≤ 2*(r-a)^5 := by
    gcongr
    linarith
  exact (div_le_div₀ (by positivity) le_rfl (by positivity) hd).trans_eq (by field_simp; ring)

/-- Assemble the coordinate curls and compare them in the Euclidean norm. -/
def H (g j a : ℝ) (p : V) :=
  ![rotation g j a p x,rotation g j a p y,rotation g j a p z]

def remainderVector (g j a r : ℝ) (n : V) :=
  H g j a (r • n) - (g/(4*π*r^3)) • tensor n (moment a j)

theorem projected {p : V} {δ : ℝ} (hd : 0 < δ) (hs : apart p a δ) (g j : ℝ) (w : V) :
    dot (H g j a p) w = rotation g j a p w := by
  have hi (v : V) : IntervalIntegrable (flux p a v) MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hn := (hd.trans_le (hs θ)).ne'
    unfold flux invR
    refine ContinuousAt.mul ?_ (ContinuousAt.div continuousAt_const ?_ (pow_ne_zero 3 hn))
    all_goals simp only [magnitude,CircleWire.loc,E,T,dot,Forces.cross]; fun_prop
  have he : flux p a w = fun θ =>
      flux p a x θ*w 0 + flux p a y θ*w 1 + flux p a z θ*w 2 := by
    funext θ
    simp [flux,dot,x,y,z]
    ring
  change rotation g j a p x*w 0 + rotation g j a p y*w 1 + rotation g j a p z*w 2 = _
  simp only [CircleWire.curl hd hs,CircleWire.field]
  rw [he,intervalIntegral.integral_add (((hi x).mul_const (w 0)).add
    ((hi y).mul_const (w 1))) ((hi z).mul_const (w 2)),
    intervalIntegral.integral_add ((hi x).mul_const (w 0)) ((hi y).mul_const (w 1)),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  ring

theorem norm_bound (hg : 0 < g) (ha : 0 < a) (hr : a < r) (hn : dot n n = 1) (j : ℝ) :
    magnitude (remainderVector g j a r n) ≤ 3*g*|j| * a^4/(2*(r-a)^5) := by
  have hs : apart (r • n) a (r-a) := clearance ha hr hn ⟨ha.le,le_rfl⟩
  let u := remainderVector g j a r n
  change magnitude u ≤ _
  by_cases hu : 0 < magnitude u
  · have he : dot u (Forces.unit u) = magnitude u := by
      rw [show dot u (Forces.unit u) = dot (Forces.unit u) u by unfold dot; ring,
        Forces.unit,Forces.dot_scale,show dot u u = magnitude u ^ 2 from
          (sq_sqrt (KernBound.positive u)).symm]
      field_simp
    have hp (w : V) : dot u w = rotation g j a (r • n) w - leading g j a r n w := by
      rw [← projected (sub_pos.mpr hr) hs]
      simp only [u,remainderVector,leading,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [← he,hp]
    exact (le_abs_self _).trans (remainder hg ha hr hn j (NewtonKernel.unit_sq hu))
  · exact (le_of_not_gt hu).trans (by have := sub_pos.mpr hr; positivity)

end TriOctagon.Dipole
