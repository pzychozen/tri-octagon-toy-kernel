module

public import TriOctagon.Native

/-! Common phase on the nonzero chart, and conjugate shift even at zero. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Symmetry
open Native
open scoped ComplexConjugate
variable {n : ℕ}

theorem pair_angle (a b : ℂ) :
    pair a b = Real.Angle.sin ((3:ℕ) • ((b.arg : Real.Angle) - a.arg)) := by
  rw [← Real.Angle.coe_sub, ← Real.Angle.coe_nsmul, Real.Angle.sin_coe, nsmul_eq_mul]
  norm_num [pair]

theorem pair_rotate {c a b : ℂ} (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    pair (c*a) (c*b) = pair a b := by
  rw [pair_angle, pair_angle, Complex.arg_mul_coe_angle hc hb,
    Complex.arg_mul_coe_angle hc ha, add_sub_add_left_eq_sub]

theorem pair_conj (a b : ℂ) : pair (conj a) (conj b) = -pair a b := by
  rw [pair_angle, pair_angle, Complex.arg_conj_coe_angle, Complex.arg_conj_coe_angle,
    neg_sub_neg, ← neg_sub, smul_neg, Real.Angle.sin_neg]

def rotate (c : ℂ) (x : State n) : State n := fun i => c * x i

theorem pre_rotate (eps g : ℝ) (k : Wells n) (x : State n) {c : ℂ} (hc : ‖c‖ = 1) :
    pre eps g k (rotate c x) = rotate c (pre eps g k x) := by
  funext i
  simp only [rotate,pre,lap,norm_mul,hc,one_mul]
  ring

theorem sync_rotate (l : ℝ) (v : State n) {c : ℂ} (hc : c ≠ 0) (hv : ∀ i, v i ≠ 0) :
    sync l (rotate c v) = rotate c (sync l v) := by
  funext i
  simp only [sync, rotate, turn, kick, pair_rotate hc (hv _) (hv _), mul_assoc]

theorem step_rotate (eps g l : ℝ) (k : Wells n) (x : State n)
    {c : ℂ} (hc : ‖c‖ = 1) (h : ∀ i, pre eps g k x i ≠ 0) :
    step eps g l k (rotate c x) = rotate c (step eps g l k x) := by
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  rw [step, pre_rotate eps g k x hc, sync_rotate l _ hn h]
  rfl

/-- A zero prestage entry has prescribed angle zero under every common rotation. -/
def v0 : State 3 := fun i => if i = 0 then 0 else 1

theorem zero_breaks_rotation (k : Wells 3) :
    step 0 0 Real.pi k (rotate Complex.I v0) 1 = -Complex.I ∧
    rotate Complex.I (step 0 0 Real.pi k v0) 1 = Complex.I := by
  have hij : (1:ZMod 3)+1 ≠ 0 := by decide
  have hp : pair Complex.I 0 = 1 := by
    rw [pair, Complex.arg_zero, Complex.arg_I, Real.sin_three_mul, zero_sub,
      Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hp' : pair 1 0 = 0 := by simp [pair]
  simp [step,sync,turn,kick,pre,rotate,v0,hij,hp,hp',Complex.exp_pi_mul_I]

/-- This symmetry permits zeros. Only the wells must repeat across the shift. -/
def Mirror (s : ZMod n) (v : State n) : Prop := ∀ i, v (i+s) = conj (v i)

theorem pre_mirror (eps g : ℝ) (s : ZMod n) (k : Wells n) (x : State n)
    (hk : ∀ i, k (i+s) = k i) (h : Mirror s x) : Mirror s (pre eps g k x) := by
  intro i
  unfold Mirror at h
  simp [pre,lap,show i+s-1 = i-1+s by ring,show i+s+1 = i+1+s by ring,hk,h,map_ofNat]

theorem sync_mirror (l : ℝ) (s : ZMod n) (v : State n) (h : Mirror s v) :
    Mirror s (sync l v) := by
  intro i
  unfold Mirror at h
  have hk : kick l v (i+s) = -kick l v i := by
    simp only [kick,show i+s-1 = i-1+s by ring,show i+s+1 = i+1+s by ring,h,pair_conj]
    ring
  simp [sync,turn,hk,h,← Complex.exp_conj]

theorem iterate_mirror (eps g l : ℝ) (s : ZMod n) (k : Wells n) (x : State n)
    (hk : ∀ i, k (i+s) = k i) (h : Mirror s x) (t : ℕ) :
    Mirror s ((step eps g l k)^[t] x) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact sync_mirror _ _ _ (pre_mirror _ _ _ _ _ hk ih)

/-- The alternating imaginary Fourier coefficient vanishes by six exact cancellations. -/
theorem no_imaginary_six (v : State 12) (h : Mirror 6 v) :
    ((v 0).im - (v 1).im + (v 2).im - (v 3).im + (v 4).im - (v 5).im) +
    ((v 6).im - (v 7).im + (v 8).im - (v 9).im + (v 10).im - (v 11).im) = 0 := by
  have cancel (i : ZMod 12) : (v (i+6)).im = -(v i).im := by rw [h]; rfl
  have h0 : (v 6).im = -(v 0).im := cancel 0
  have h1 : (v 7).im = -(v 1).im := cancel 1
  have h2 : (v 8).im = -(v 2).im := cancel 2
  have h3 : (v 9).im = -(v 3).im := cancel 3
  have h4 : (v 10).im = -(v 4).im := cancel 4
  have h5 : (v 11).im = -(v 5).im := cancel 5
  rw [h0,h1,h2,h3,h4,h5]
  ring

end TriOctagon.Symmetry
