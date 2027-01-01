module

public import Std

/-!
# Finite compression of an arithmetic moment stream

The Hankel blocks, the shift on basis elements and symmetry are hypotheses.
The argument uses only finitely many moments even when the same tail is
added to both constructions. Spectral positivity and analytic identification
of the target require separate arguments.
-/

@[expose] public section
namespace TriOctagon.SRGDCompression
open Lean.Grind Std

variable {V W : Type}
def orbit (T : V → V) (v : V) : Nat → V
  | 0 => v
  | n+1 => T (orbit T v n)

theorem slide (T : V → V) (B : V → V → W)
    (symm : ∀ x y, B (T x) y = B x (T y)) (v : V) (i j : Nat) :
    B (orbit T v i) (orbit T v j) = B v (orbit T v (i+j)) := by
  induction i generalizing j with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit, symm, show T (orbit T v j) = orbit T v (j+1) from rfl, ih]
    rw [show i+(j+1) = i+1+j by omega]

-- In the polynomial basis, the first n-1 columns shift.
theorem columns {n : Nat} (T : V → V) (e : Nat → V)
    (step : ∀ j, j+1 < n → T (e j) = e (j+1)) (i : Nat) (hi : i < n) :
    orbit T (e 0) i = e i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [orbit,ih (by omega),step i hi]

-- The two Hankel blocks, plus the shift and symmetry laws, reproduce
-- every monomial of degree strictly less than 2*n.
theorem quadrature {n : Nat} (T : V → V) (e : Nat → V) (B : V → V → W)
    (m : Nat → W) (symm : ∀ x y, B (T x) y = B x (T y))
    (step : ∀ j, j+1 < n → T (e j) = e (j+1))
    (h0 : ∀ i j, i < n → j < n → B (e i) (e j) = m (i+j))
    (h1 : ∀ i j, i < n → j < n → B (e i) (T (e j)) = m (i+j+1))
    (k : Nat) (hk : k < 2*n) : B (e 0) (orbit T (e 0) k) = m k := by
  by_cases last : k = 2*n-1
  · have hn : n-1 < n := by omega
    have hk' : k = (n-1)+((n-1)+1) := by omega
    rw [hk', ← slide T B symm,show orbit T (e 0) ((n-1)+1) = T (orbit T (e 0) (n-1)) from rfl,columns T e step (n-1) hn,
        h1 _ _ hn hn, Nat.add_assoc]
  · let i := k/2
    let j := k-i
    have hi : i < n := by dsimp [i]; omega
    have hj : j < n := by dsimp [i,j]; omega
    have hk' : k = i+j := by dsimp [i,j]; omega
    rw [hk', ← slide T B symm,columns T e step _ hi,columns T e step _ hj,h0 _ _ hi hj]

private theorem ind2 {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ n, motive n → motive (n+1) → motive (n+2)) (n : Nat) : motive n := by
  suffices motive n ∧ motive (n+1) from this.1
  induction n with
  | zero => exact ⟨zero,one⟩
  | succ k ih => exact ⟨ih.2,more k ih.1 ih.2⟩

variable {R : Type} [CommRing R]
-- Wave n,j represents <x^j T_n(1-c*x)> for the indicated moment stream.
def wave (c : R) (m : Nat → R) : Nat → Nat → R
  | 0,j => m j
  | 1,j => m j - c*m (j+1)
  | n+2,j => 2*(wave c m (n+1) j - c*wave c m (n+1) (j+1)) - wave c m n j

theorem wave_prefix (c : R) (m p : Nat → R) (K : Nat) (h : ∀ i, i<K → m i = p i)
    (k j : Nat) (hj : k+j < K) : wave c m k j = wave c p k j := by
  induction k using ind2 generalizing j with
  | zero => simp only [wave, h j (by omega)]
  | one => simp only [wave,h j (by omega),h (j+1) (by omega)]
  | more n hn hn1 =>
    simp only [wave, hn1 j (by omega), hn1 (j+1) (by omega), hn j (by omega)]

theorem add_tail (c : R) (m p : Nat → R) (k j : Nat) :
    wave c (fun i => m i+p i) k j = wave c m k j + wave c p k j := by
  induction k using ind2 generalizing j with
  | zero => rfl
  | one => simp only [wave]; grind
  | more n hn hn1 =>
    simp only [wave, hn1 j, hn1 (j+1), hn j]
    grind

-- The leading coefficient of T_k(1-c*x) written without division.
def leading (c : R) : Nat → R
  | 0 => 1
  | 1 => -c
  | n+2 => -2*c * leading c (n+1)

theorem first_error (c : R) (m p : Nat → R) (k j : Nat)
    (h : ∀ i, i < k+j → m i = p i) :
    wave c m k j - wave c p k j = leading c k * (m (k+j)-p (k+j)) := by
  induction k using ind2 generalizing j with
  | zero => simp only [wave, leading, Nat.zero_add]; grind
  | one =>
    have v := h j (by omega)
    simp only [wave,leading,show 1+j = j+1 by omega]
    grind
  | more n hn hn1 =>
    have t1 := wave_prefix c m p _ h (n+1) j (by omega)
    have t2 := wave_prefix c m p _ h n j (by omega)
    have e : (n+1)+(j+1) = (n+2)+j := by omega
    have step := hn1 (j+1) (by rw [e]; exact h)
    rw [e] at step
    simp only [wave,leading,t1,t2]
    grind

-- At degree 2n self-adjointness reduces the predicted moment to the squared
-- norm of projection. The remaining scalar Schur pivot is the first error.
theorem projection_error {V : Type} (T : V → V) (v : V) (B : V → V → R)
    (symm : ∀ x y, B (T x) y = B x (T y)) (m : Nat → R)
    (n : Nat) (c : R) (exactLow : ∀ k, k < n+n → m k = B v (orbit T v k)) :
    wave c m (n+n) 0 - wave c (fun k => B v (orbit T v k)) (n+n) 0 =
      leading c (n+n) * (m (n+n) - B (orbit T v n) (orbit T v n)) := by
  rw [first_error c m (fun k => B v (orbit T v k)) (n+n) 0 exactLow,slide T B symm]
  rfl

-- Add the same arbitrary infinite-tail moment stream on both sides.
-- The assumptions concern only the head's two Hankel blocks.
theorem head_and_tail {n : Nat} (T : V → V) (e : Nat → V) (B : V → V → R)
    (m tail : Nat → R) (c : R) (symm : ∀ x y, B (T x) y = B x (T y))
    (step : ∀ j, j+1 < n → T (e j) = e (j+1))
    (h0 : ∀ i j, i < n → j < n → B (e i) (e j) = m (i+j))
    (h1 : ∀ i j, i < n → j < n → B (e i) (T (e j)) = m (i+j+1)) :
    let exactStream := fun i => m i + tail i
    let built := fun i => B (e 0) (orbit T (e 0) i) + tail i
    (∀ k, k < n+n → wave c exactStream k 0 = wave c built k 0) ∧
    (wave c exactStream (n+n) 0 - wave c built (n+n) 0 =
      leading c (n+n) * (m (n+n) - B (orbit T (e 0) n) (orbit T (e 0) n))) := by
  let p := fun i => B (e 0) (orbit T (e 0) i)
  have low : ∀ k, k < n+n → m k = p k := by
    intro k hk
    exact (quadrature T e B m symm step h0 h1 k (by omega)).symm
  constructor
  · intro k hk
    apply wave_prefix c _ _ (n+n) _ k 0 (by omega)
    intro i hi
    exact congrArg (fun x => x + tail i) (low i hi)
  · have er := projection_error T (e 0) B symm m n c low
    change wave c (fun i => m i+tail i) (n+n) 0 - wave c (fun i => p i+tail i) (n+n) 0 = _
    rw [add_tail,add_tail]
    change wave c m (n+n) 0 - wave c p (n+n) 0 = _ at er
    grind

/-- At an even positive lag the leading coefficient has a fixed sign.
The factor two clears the denominator in the Chebyshev formula. -/
theorem leading_even (α : R) (n : Nat) (hn : 0 < n) :
    2 * leading (2*α) (n+n) = (4*α)^(n+n) := by
  have aux (i : Nat) : 2 * leading (2*α) (i+i+2) = (4*α)^(i+i+2) := by
    induction i with
    | zero =>
      change 2 * leading (2*α) 2 = (4*α)^2
      rw [leading, leading, Semiring.pow_succ, Semiring.pow_one]
      grind
    | succ i ih =>
      rw [show i+1+(i+1)+2 = i+i+2+2 by omega]
      rw [leading, show i+i+2+1 = i+i+1+2 by omega, leading,
        Semiring.pow_succ, Semiring.pow_succ]
      grind
  rw [show n+n = (n-1)+(n-1)+2 by omega]
  exact aux _

/-- Raw lag formula with the article's factor 18. The last scalar difference
is the residual squared norm if the compressed orbit is a projection. -/
theorem raw_first_error {n : Nat} (T : V → V) (e : Nat → V) (B : V → V → R)
    (m tail : Nat → R) (α : R) (hn : 0 < n)
    (symm : ∀ x y, B (T x) y = B x (T y))
    (step : ∀ j, j+1 < n → T (e j) = e (j+1))
    (h0 : ∀ i j, i < n → j < n → B (e i) (e j) = m (i+j))
    (h1 : ∀ i j, i < n → j < n → B (e i) (T (e j)) = m (i+j+1)) :
    let target := fun k => 18 * wave (2*α) (fun i => m i + tail i) k 0
    let model := fun k => 18 * wave (2*α)
      (fun i => B (e 0) (orbit T (e 0) i) + tail i) k 0
    (∀ k, k < n+n → target k = model k) ∧
      target (n+n) - model (n+n) =
        9 * (4*α)^(n+n) * (m (n+n) - B (orbit T (e 0) n) (orbit T (e 0) n)) := by
  have a := head_and_tail T e B m tail (2*α) symm step h0 h1
  constructor
  · intro k hk
    exact congrArg (fun w => 18*w) (a.1 k hk)
  · dsimp only
    have eq := a.2
    rw [← leading_even α n hn]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A strictly positive residual gives a strict shortfall at lag 2n. -/
theorem deficit (target model α pivot : R) (n : Nat)
    (pos : 0 < pivot) (scale : 0 < α)
    (eq : target-model = 9*(4*α)^(n+n)*pivot) : model < target := by
  have powers (k : Nat) : 0 < (4*α)^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_pos ih (by grind)
  have p := OrderedRing.mul_pos (powers (n+n)) pos
  grind

end TriOctagon.SRGDCompression
