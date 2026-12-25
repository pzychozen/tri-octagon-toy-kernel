module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
Exact arithmetic for Paper A §§2,6 and kernel_physics/dynamics.py.
The predecessor and successor are counted separately even on the doubled 2-cycle.
States of the scientific model use n = 3q > 0. No random number or clock is implicit.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.Native

abbrev State (n : ℕ) := ZMod n → ℂ
abbrev Wells (n : ℕ) := ZMod n → ℝ
variable {n : ℕ}

/-- The harmonic-3 increment, measured from the same simultaneous prestage. -/
def pair (a b : ℂ) : ℝ := Real.sin (3 * (b.arg - a.arg))
def kick (l : ℝ) (v : State n) (i : ZMod n) : ℝ :=
  l * (pair (v i) (v (i-1)) + pair (v i) (v (i+1)))

def lap (x : State n) : State n := fun i => x (i-1) + x (i+1) - 2 * x i

def graph (g : ℝ) (x : State n) : State n := fun i => x i + (g : ℂ) * lap x i

def pre (eps g : ℝ) (k : Wells n) (x : State n) : State n := fun i =>
  x i + (eps : ℂ) * x i * ((k i : ℂ) - (‖x i‖ : ℂ)^2) + (g : ℂ) * lap x i

def turn (z : ℂ) (d : ℝ) : ℂ :=
  z * Complex.exp ((d : ℂ) * Complex.I)

def sync (l : ℝ) (v : State n) : State n := fun i => turn (v i) (kick l v i)

def step (eps g l : ℝ) (k : Wells n) (x : State n) : State n :=
  sync l (pre eps g k x)

/-- Offset before synchronization and an external sample afterward.
This records the mathematical ordering of the optional TORMENT terms. -/
def extended (eps g l : ℝ) (k : Wells n) (offset sample x : State n) : State n :=
  sync l (pre eps g k x + offset) + sample

theorem deterministic_specialization (eps g l : ℝ) (k : Wells n) (x : State n) :
    extended eps g l k 0 0 x = step eps g l k x := by
  simp [extended, step]

theorem arg_origin : Complex.arg 0 = 0 := Complex.arg_zero

theorem turn_eq_polar (z : ℂ) (d : ℝ) :
    turn z d = (‖z‖ : ℂ) * Complex.exp (((z.arg + d : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I]
  rfl

@[simp] theorem turn_norm (z : ℂ) (d : ℝ) : ‖turn z d‖ = ‖z‖ := by
  simp [turn, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem turn_zero (z : ℂ) : turn z 0 = z := by simp [turn]

theorem pair_swap (a b : ℂ) : pair b a = -pair a b := by
  unfold pair
  rw [← Real.sin_neg]
  congr 1
  ring

@[simp] theorem pair_self (z : ℂ) : pair z z = 0 := by simp [pair]

theorem kick_zero_sum (l : ℝ) (v : State 3) :
    kick l v 0 + kick l v 1 + kick l v 2 = 0 := by
  have h : (0 : ZMod 3) - 1 = 2 := by decide
  have h' : (1 : ZMod 3) + 1 = 2 := by decide
  have h'' : (2 : ZMod 3) - 1 = 1 := by decide
  have h''' : (2 : ZMod 3) + 1 = 0 := by decide
  simp only [kick, h, h', h'', h''', zero_add, sub_self]
  rw [pair_swap (v 0) (v 1), pair_swap (v 0) (v 2), pair_swap (v 1) (v 2)]
  ring

/-- Global directed phase balance also preserves the complex triad product. -/
theorem sync_product (l : ℝ) (v : State 3) :
    sync l v 0 * sync l v 1 * sync l v 2 = v 0 * v 1 * v 2 := by
  have h : Complex.exp ((kick l v 0 : ℂ) * Complex.I) *
      Complex.exp ((kick l v 1 : ℂ) * Complex.I) *
      Complex.exp ((kick l v 2 : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_add, kick_zero_sum]
    simp
  unfold sync turn
  calc
    _ = v 0 * v 1 * v 2 * (Complex.exp ((kick l v 0 : ℂ) * Complex.I) *
          Complex.exp ((kick l v 1 : ℂ) * Complex.I) *
          Complex.exp ((kick l v 2 : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [h,mul_one]

theorem sync_off (v : State n) : sync 0 v = v := by
  funext i
  simp [sync, kick]

theorem sync_equal (v : State n) (l : ℝ) (h : ∀ i j, v i = v j) : sync l v = v := by
  funext i
  simp only [sync, kick, h (i-1) i, h (i+1) i, pair_self, add_zero, mul_zero, turn_zero]

theorem norm_step (eps g l : ℝ) (k : Wells n) (x : State n) (i : ZMod n) :
    ‖step eps g l k x i‖ = ‖pre eps g k x i‖ := turn_norm _ _

theorem zero_iff (eps g l : ℝ) (k : Wells n) (x : State n) (i : ZMod n) :
    step eps g l k x i = 0 ↔ pre eps g k x i = 0 := by
  rw [← norm_eq_zero, norm_step, norm_eq_zero]

theorem uniform_fixed (eps g l : ℝ) (z : ℂ) :
    step (n:=n) eps g l (fun _ => ‖z‖^2) (fun _ => z) = fun _ => z := by
  have h : pre (n:=n) eps g (fun _ => ‖z‖^2) (fun _ => z) = fun _ => z := by
    funext i
    simp only [pre, lap, Complex.ofReal_pow]
    ring
  unfold step
  rw [h]
  exact sync_equal _ _ (fun _ _ => rfl)

theorem graph_only (g : ℝ) (x : State n) (k : Wells n) :
    step 0 g 0 k x = graph g x := by
  rw [step, sync_off]
  funext i
  simp [pre, graph]

/-- Direction-independent amplitude kick can increase the prestage radius. -/
theorem overshoot (l : ℝ) (i : ZMod 3) :
    step 1 (1/5) l (fun _ => 1) (fun _ => 2) i = -4 := by
  have h : pre (n:=3) 1 (1/5) (fun _ => 1) (fun _ => 2) = fun _ => -4 := by
    funext j
    norm_num [pre, lap]
  rw [step,h,sync_equal _ _ (fun _ _ => rfl)]

end TriOctagon.Native
