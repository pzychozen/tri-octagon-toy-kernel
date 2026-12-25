module

public import TriOctagon.Readouts

/-!
# Paper E and the Z lens

The angles are clock angles. Frozen angular identities hold with the
amplitude and offset fixed. The observer takes an already committed triad.
No clock, envelope or average enters the native recurrence.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Lens

open TriOctagon.Readouts
open scoped Real ComplexConjugate

def rho (z : Triad) : ℝ := Real.sqrt (intensity z) / (1 + Real.sqrt (intensity z))
def harmonic (a lock θ : ℝ) : ℝ := a * Real.cos (3 * (θ - lock))
def sample (a lock : ℝ) (q : ℤ) : ℝ := harmonic a lock (π * q / 6)

theorem saturation (z : Triad) : 0 ≤ rho z ∧ rho z < 1 := by
  have h := Real.sqrt_nonneg (intensity z)
  unfold rho
  exact ⟨div_nonneg h (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem harmonic_shift (a lock θ : ℝ) :
    harmonic a lock (θ + π/3) = -harmonic a lock θ ∧
    harmonic a lock (θ + 2*π/3) = harmonic a lock θ := by
  unfold harmonic
  rw [show 3 * (θ + π / 3 - lock) = 3 * (θ - lock) + π by ring, Real.cos_add_pi,
    show 3 * (θ + 2*π / 3 - lock) = 3 * (θ - lock) + 2*π by ring, Real.cos_add_two_pi,
    mul_neg]
  exact ⟨rfl, rfl⟩

theorem two_ticks (a lock : ℝ) (q : ℤ) : sample a lock (q+2) = -sample a lock q := by
  unfold sample
  rw [show π * ((q + 2 : ℤ) : ℝ) / 6 = π * q / 6 + π/3 by push_cast; ring]
  exact (harmonic_shift a lock _).1

theorem four_ticks (a lock : ℝ) (q : ℤ) : sample a lock (q+4) = sample a lock q := by
  rw [show q + 4 = q + 2 + 2 by ring, two_ticks, two_ticks, neg_neg]

/-- Paper E (7). The four values repeat three times on the twelve-sector clock. -/
theorem first_four (a lock : ℝ) :
    sample a lock 0 = a * Real.cos (3*lock) ∧ sample a lock 1 = a * Real.sin (3*lock) ∧
    sample a lock 2 = -(a * Real.cos (3*lock)) ∧ sample a lock 3 = -(a * Real.sin (3*lock)) := by
  have h0 : sample a lock 0 = a * Real.cos (3*lock) := by simp [sample, harmonic]
  have h1 : sample a lock 1 = a * Real.sin (3*lock) := by
    unfold sample harmonic
    rw [Int.cast_one, show 3 * (π * 1 / 6 - lock) = π / 2 - 3*lock by ring,
      Real.cos_pi_div_two_sub]
  refine ⟨h0, h1, ?_, ?_⟩
  · exact (two_ticks a lock 0).trans (congrArg Neg.neg h0)
  · exact (two_ticks a lock 1).trans (congrArg Neg.neg h1)

/-- An integer tick hits an extremal level iff the lock is an integer
multiple of π/6. Squaring compares magnitudes for either sign of amplitude. -/
theorem exact_hit {a : ℝ} (ha : a ≠ 0) (lock : ℝ) :
    (∃ q : ℤ, sample a lock q ^ 2 = a ^ 2) ↔ ∃ k : ℤ, lock = π * k / 6 := by
  constructor
  · rintro ⟨q, h⟩
    rw [sample, harmonic, mul_pow] at h
    have hc : Real.cos (3 * (π * q / 6 - lock)) ^ 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 ha) (h.trans (mul_one _).symm)
    rw [sq, mul_self_eq_one_iff, ← Real.sin_eq_zero_iff_cos_eq, Real.sin_eq_zero_iff] at hc
    obtain ⟨n, hn⟩ := hc
    refine ⟨q - 2*n, ?_⟩
    push_cast
    linarith only [hn]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [sample, harmonic]⟩

theorem macro_cone (z θ : ℝ) :
    (z * Real.cos θ)^2 + (z * Real.sin θ)^2 = z^2 := by
  rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq, mul_one]

/-! ## The exact slack in the chiral Gram bound -/

def xx (z : Triad) := (z 0).re ^ 2 + (z 1).re ^ 2 + (z 2).re ^ 2
def yy (z : Triad) := (z 0).im ^ 2 + (z 1).im ^ 2 + (z 2).im ^ 2
def xy (z : Triad) := (z 0).re * (z 0).im + (z 1).re * (z 1).im + (z 2).re * (z 2).im

theorem chiral_slack (z : Triad) :
    (intensity z / 2)^2 - chiralSq z = ((xx z - yy z)/2)^2 + xy z ^ 2 := by
  have hg : chiralSq z = xx z * yy z - xy z ^ 2 := gram z
  have hi : intensity z = xx z + yy z := by
    simp only [intensity, xx, yy, Complex.normSq_apply]
    ring
  rw [hi, hg]
  ring

theorem chiral_bound (z : Triad) : chiralSq z ≤ (intensity z / 2)^2 := by
  linarith only [chiral_slack z, sq_nonneg ((xx z - yy z)/2), sq_nonneg (xy z)]

theorem chiral_equality (z : Triad) :
    chiralSq z = (intensity z / 2)^2 ↔ xx z = yy z ∧ xy z = 0 := by
  constructor
  · intro h
    have hp : ((xx z - yy z)/2)^2 = 0 := by
      linarith only [h, chiral_slack z, sq_nonneg ((xx z - yy z)/2), sq_nonneg (xy z)]
    have hq : xy z ^ 2 = 0 := by linarith only [h, chiral_slack z, hp]
    exact ⟨by linarith only [sq_eq_zero_iff.mp hp], sq_eq_zero_iff.mp hq⟩
  · rintro ⟨hx, hy⟩
    have he := chiral_slack z
    rw [hx, hy] at he
    linarith only [he]

/-! ## Staged K and committed H, Paper E (39)–(40) -/

def staged (z : Triad) (scale lock θ decay t : ℝ) : ℝ :=
  harmonic (scale * rho z) lock θ * Real.exp (-decay*t)

def cubic (z : Triad) := (z 0 * conj (z 1) * z 2).im
def innovation (z : Triad) := cubic z / (1 + |cubic z|)
def advance (m : ℝ) (z : Triad) := 99/100 * m + 1/100 * innovation z
def committed (z : Triad) (scale lock θ m : ℝ) : ℝ := harmonic (scale * rho z) lock θ + m

/-- z 0 is the first newly committed state, used to compute memory 1. -/
def memory (z : ℕ → Triad) (m : ℝ) : ℕ → ℝ
  | 0 => m
  | n+1 => advance (memory z m n) (z n)

/-- Atlas 06 permits arbitrary innovations in the closed interval. -/
def ema (u : ℕ → ℝ) (m : ℝ) : ℕ → ℝ
  | 0 => m
  | n+1 => 99/100 * ema u m n + 1/100 * u n

theorem ema_interval (u : ℕ → ℝ) (m : ℝ) (hm : |m| ≤ 1)
    (hu : ∀ t, |u t| ≤ 1) (n : ℕ) : |ema u m n| ≤ 1 := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [ema,abs_le]
    have ha := abs_le.mp ih
    have hb := abs_le.mp (hu n)
    constructor <;> linarith

theorem ema_decay (b m : ℝ) (n : ℕ) :
    ema (fun _ => b) m n - b = (99/100)^n * (m-b) := by
  induction n with
  | zero => simp [ema]
  | succ n ih =>
    rw [ema,pow_succ,mul_right_comm,← ih]
    ring

theorem memory_eq_ema (z : ℕ → Triad) (m : ℝ) (n : ℕ) :
    memory z m n = ema (fun t => innovation (z t)) m n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [memory,advance,ema,ih]

theorem innovation_bound (z : Triad) : |innovation z| < 1 := by
  have h := abs_nonneg (cubic z)
  have hd : 0 < 1 + |cubic z| := by linarith
  rw [innovation, abs_div, abs_of_pos hd, div_lt_one hd]
  linarith

theorem advance_bound {m : ℝ} (hm : |m| ≤ 1) (z : Triad) : |advance m z| < 1 := by
  have h := innovation_bound z
  rw [abs_le] at hm
  rw [abs_lt] at h
  rw [advance, abs_lt]
  constructor <;> linarith

theorem memory_bound (z : ℕ → Triad) {m : ℝ} (hm : |m| ≤ 1) (n : ℕ) :
    |memory z m (n+1)| < 1 := by
  induction n with
  | zero => exact advance_bound hm _
  | succ n ih => exact advance_bound ih.le _

theorem memory_sum (z : ℕ → Triad) (m : ℝ) (n : ℕ) :
    memory z m n = (99/100)^n * m +
      1/100 * ∑ k ∈ Finset.range n, (99/100)^(n-1-k) * innovation (z k) := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
    rw [memory, advance, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, pow_succ]
    have hsum : ∑ k ∈ Finset.range n, (99/100)^(n-k) * innovation (z k) =
        99/100 * ∑ k ∈ Finset.range n, (99/100)^(n-1-k) * innovation (z k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [show n-k = n-1-k + 1 by omega, pow_succ]
      ring
    rw [hsum]
    ring

theorem staged_flip (z : Triad) (scale lock θ decay t : ℝ) :
    staged z scale lock (θ+π/3) decay t = -staged z scale lock θ decay t := by
  rw [staged, staged, (harmonic_shift _ _ _).1, neg_mul]

theorem committed_flip_iff (z : Triad) (scale lock θ m : ℝ) :
    committed z scale lock (θ+π/3) m = -committed z scale lock θ m ↔ m = 0 := by
  unfold committed
  rw [(harmonic_shift _ _ _).1]
  constructor <;> intro h <;> linarith

/-- Mirror states have identical staged readings. After one commit at
the same initial memory, only the innovation distinguishes their H readings. -/
theorem mirror_response (z : Triad) (scale lock θ decay t m : ℝ) :
    staged z scale lock θ decay t = staged (mirror z) scale lock θ decay t ∧
    committed z scale lock θ (advance m z) -
      committed (mirror z) scale lock θ (advance m (mirror z)) = innovation z / 50 := by
  have hr : rho (mirror z) = rho z := by
    unfold rho
    rw [(mirror_squared z).2.2.1]
  have hc : cubic (mirror z) = -cubic z := by
    have h : mirror z 0 * conj (mirror z 1) * mirror z 2 =
        conj (z 0 * conj (z 1) * z 2) := by simp [mirror]
    rw [cubic, h, Complex.conj_im, cubic]
  simp only [staged, committed, advance, innovation, hr, hc, abs_neg]
  exact ⟨trivial, by ring⟩

theorem imaginary_witness (scale lock θ m : ℝ) :
    let z : Triad := fun _ => Complex.I
    committed z scale lock θ (advance m z) -
      committed (mirror z) scale lock θ (advance m (mirror z)) = 1/100 := by
  dsimp only
  rw [(mirror_response _ scale lock θ 0 0 m).2]
  norm_num [innovation, cubic, Complex.mul_im, Complex.mul_re]

end TriOctagon.Lens
