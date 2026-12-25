module

public import TriOctagon.Symmetry

/-!
# Raw Hermitian coherence and regular returns

RET §§2–3. All coefficients are fixed, and regularity is required only
on the finite block whose return is being tested.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.Coherence
open Native Symmetry
open scoped ComplexConjugate
variable {n : ℕ} {x y : State n}

/-- H = x x†, with no trace normalization. -/
def raw (x : State n) (i j : ZMod n) : ℂ := x i * conj (x j)

theorem diagonal (x : State n) (i : ZMod n) :
    raw x i i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [raw, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem modulus_eq (h : raw y = raw x) (i : ZMod n) : ‖y i‖ = ‖x i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [← diagonal, ← diagonal, h]

theorem raw_rotate (x : State n) {c : ℂ} (hc : ‖c‖ = 1) :
    raw (rotate c x) = raw x := by
  have hu : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  funext i j
  simp only [raw, rotate, map_mul]
  calc
    _ = c * conj c * (x i * conj (x j)) := by ring
    _ = _ := by rw [hu, one_mul]

theorem nonzero_pivot (hx : x ≠ 0) : ∃ j, x j ≠ 0 := by
  by_contra! h
  exact hx (funext h)

theorem rotate_injective (hx : x ≠ 0) :
    Function.Injective (fun c : ℂ => rotate c x) := by
  obtain ⟨j,hj⟩ := nonzero_pivot hx
  intro a b h
  exact mul_right_cancel₀ hj (congrFun h j)

theorem recover_at (h : raw y = raw x) (j : ZMod n) (hj : x j ≠ 0) :
    ‖y j / x j‖ = 1 ∧ y = rotate (y j / x j) x := by
  have hu : ‖y j / x j‖ = 1 := by
    rw [norm_div, modulus_eq h, div_self (norm_ne_zero_iff.mpr hj)]
  have hy : y j ≠ 0 := norm_ne_zero_iff.mp (by
    rw [modulus_eq h]
    exact norm_ne_zero_iff.mpr hj)
  have he : raw y = raw (rotate (y j / x j) x) := h.trans (raw_rotate x hu).symm
  have hp : rotate (y j / x j) x j = y j := div_mul_cancel₀ _ hj
  refine ⟨hu, ?_⟩
  funext i
  apply mul_right_cancel₀ ((map_ne_zero (conj : ℂ →+* ℂ)).mpr hy)
  have hh := congrFun (congrFun he i) j
  rw [raw, raw, hp] at hh
  exact hh

theorem raw_iff (hx : x ≠ 0) :
    raw y = raw x ↔ ∃! c : ℂ, ‖c‖ = 1 ∧ y = rotate c x := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := nonzero_pivot hx
    obtain ⟨hc,he⟩ := recover_at h j hj
    refine ⟨_, ⟨hc,he⟩, ?_⟩
    intro b hb
    exact rotate_injective hx (hb.2.symm.trans he)
  · rintro ⟨c,⟨hc,rfl⟩,_⟩
    exact raw_rotate _ hc

theorem raw_zero_iff : raw y = raw (0 : State n) ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => congrArg raw h⟩
  funext i
  simpa using modulus_eq h i

theorem unit_link (h : raw y = raw x) : ∃ c : ℂ, ‖c‖ = 1 ∧ y = rotate c x := by
  by_cases hx : x = 0
  · subst x
    rw [raw_zero_iff] at h
    exact ⟨1, norm_one, by simp [h, rotate, funext_iff]⟩
  · exact ((raw_iff hx).mp h).exists

variable {eps g l : ℝ} {k : Wells n} {p : ℕ} {c : ℂ}

/-- The next raw matrix is independent of representative on the regular chart. -/
theorem autonomous (h : raw y = raw x) (hv : ∀ i, pre eps g k x i ≠ 0) (l : ℝ) :
    raw (step eps g l k y) = raw (step eps g l k x) := by
  obtain ⟨c,hc,rfl⟩ := unit_link h
  rw [step_rotate eps g l k x hc hv, raw_rotate _ hc]

def Regular (eps g l : ℝ) (k : Wells n) (x : State n) (p : ℕ) : Prop :=
  ∀ t, t < p → ∀ i, pre eps g k ((step eps g l k)^[t] x) i ≠ 0

theorem block_rotate (hr : Regular eps g l k x p) (hc : ‖c‖ = 1) (r : ℕ) (h : r ≤ p) :
    (step eps g l k)^[r] (rotate c x) = rotate c ((step eps g l k)^[r] x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (by omega), step_rotate eps g l k _ hc (hr r h)]

theorem regular_autonomous (he : raw y = raw x) (hr : Regular eps g l k x p)
    (r : ℕ) (h : r ≤ p) :
    raw ((step eps g l k)^[r] y) = raw ((step eps g l k)^[r] x) := by
  obtain ⟨c,hc,rfl⟩ := unit_link he
  rw [block_rotate hr hc _ h, raw_rotate _ hc]

theorem repeat_start (hr : Regular eps g l k x p) (hc : ‖c‖ = 1)
    (he : (step eps g l k)^[p] x = rotate c x) (m : ℕ) :
    (step eps g l k)^[m*p] x = rotate (c^m) x := by
  induction m with
  | zero => simp [rotate, funext_iff]
  | succ m ih =>
    have hm : ‖c^m‖ = 1 := by rw [norm_pow, hc, one_pow]
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih,
      block_rotate hr hm _ le_rfl, he, pow_succ]
    funext i
    simp [rotate, mul_assoc]

theorem repeat_block (hr : Regular eps g l k x p) (hc : ‖c‖ = 1)
    (he : (step eps g l k)^[p] x = rotate c x) (m r : ℕ) (h : r ≤ p) :
    (step eps g l k)^[m*p+r] x = rotate (c^m) ((step eps g l k)^[r] x) := by
  have hm : ‖c^m‖ = 1 := by rw [norm_pow, hc, one_pow]
  rw [Nat.add_comm, Function.iterate_add_apply, repeat_start hr hc he,
    block_rotate hr hm _ h]

theorem repeat_regular (hr : Regular eps g l k x p) (hc : ‖c‖ = 1)
    (he : (step eps g l k)^[p] x = rotate c x) (m r : ℕ) (h : r < p) (i : ZMod n) :
    pre eps g k ((step eps g l k)^[m*p+r] x) i ≠ 0 := by
  have hm : ‖c^m‖ = 1 := by rw [norm_pow, hc, one_pow]
  rw [repeat_block hr hc he m r h.le, pre_rotate _ _ _ _ hm]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hm]; norm_num)) (hr r h i)

/-- RET Theorem 1, including continued regularity as a conclusion. -/
theorem regular_return_iff (hx : x ≠ 0) (hr : Regular eps g l k x p) :
    raw ((step eps g l k)^[p] x) = raw x ↔
      ∃! c : ℂ, ‖c‖ = 1 ∧ (step eps g l k)^[p] x = rotate c x ∧
        ∀ m r : ℕ, r < p →
          (step eps g l k)^[m*p+r] x = rotate (c^m) ((step eps g l k)^[r] x) ∧
          (∀ i, pre eps g k ((step eps g l k)^[m*p+r] x) i ≠ 0) := by
  constructor
  · intro h
    obtain ⟨c,⟨hc,he⟩,hu⟩ := (raw_iff hx).mp h
    exact ⟨c, ⟨hc, he, fun m r hlt =>
      ⟨repeat_block hr hc he m r hlt.le, repeat_regular hr hc he m r hlt⟩⟩,
      fun b hb => hu b ⟨hb.1, hb.2.1⟩⟩
  · rintro ⟨c,⟨hc,he,_⟩,_⟩
    rw [he, raw_rotate _ hc]

/-- If the coherence return is minimal, a full return at t requires a
multiple of p and exact cancellation of the accumulated phase. -/
theorem full_return_iff (hx : x ≠ 0) (hr : Regular eps g l k x p) (hc : ‖c‖ = 1)
    (he : (step eps g l k)^[p] x = rotate c x) (hp : 0 < p)
    (hmin : ∀ r, r < p → raw ((step eps g l k)^[r] x) = raw x → r = 0)
    (t : ℕ) :
    (step eps g l k)^[t] x = x ↔ t % p = 0 ∧ c^(t/p) = 1 := by
  have ht : t/p*p + t%p = t := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hrp := Nat.mod_lt t hp
  have hm : ‖c^(t/p)‖ = 1 := by rw [norm_pow, hc, one_pow]
  have rep := repeat_block hr hc he (t/p) (t%p) hrp.le
  rw [ht] at rep
  rw [rep]
  constructor
  · intro h
    have hz := hmin _ hrp ((raw_rotate _ hm).symm.trans (congrArg raw h))
    refine ⟨hz, rotate_injective hx ?_⟩
    rw [hz, Function.iterate_zero_apply] at h
    change rotate _ x = rotate 1 x
    rw [h]
    simp [rotate, funext_iff]
  · rintro ⟨hz,hu⟩
    simp [hz,hu,rotate,funext_iff]

end TriOctagon.Coherence
