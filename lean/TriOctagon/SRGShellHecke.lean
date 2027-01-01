module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shell traces, Hecke corrections and real second-order recurrences

The two trace equations, the values at the chosen primes and the Hecke
relations are hypotheses. This module checks their arithmetic consequences
without an assumption about the geometric origin of the input data.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SRGShellHecke

/-- The proposed pair of shell traces at one index. -/
def Traces (A B σ τ : ℝ) : Prop :=
  691*A = 65520*σ + 432000*τ ∧ 691*B = 65520*(σ-τ)

theorem inversion {A B σ τ : ℝ} :
    Traces A B σ τ ↔ τ = (A-B)/720 ∧ σ = (91*A+600*B)/65520 := by
  unfold Traces
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem difference {A B σ τ : ℝ} (h : Traces A B σ τ) : A-B = 720*τ := by
  linarith [(inversion.mp h).1]

/-- The three local identities used for two distinct primes. -/
def HeckeAt (f : ℕ → ℝ) (p q : ℕ) : Prop :=
  f (p*q) = f p * f q ∧
  f (p^2) = (f p)^2 - (p:ℝ)^11 ∧ f (q^2) = (f q)^2 - (q:ℝ)^11

def normalized (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n / Real.sqrt ((n:ℝ)^11)

variable {f : ℕ → ℝ} {p q : ℕ}

theorem corrected_product (h : HeckeAt f p q) :
    (f (p*q))^2 = (f (p^2) + (p:ℝ)^11) * (f (q^2) + (q:ℝ)^11) := by
  rw [h.1,h.2.1,h.2.2]
  ring

theorem normalized_mul (h : f (p*q) = f p * f q) :
    normalized f (p*q) = normalized f p * normalized f q := by
  unfold normalized
  rw [h,Nat.cast_mul,mul_pow,Real.sqrt_mul (by positivity),div_mul_div_comm]

theorem normalized_square (f : ℕ → ℝ) (n : ℕ) :
    (normalized f n)^2 = (f n)^2 / (n:ℝ)^11 := by
  rw [normalized,div_pow,Real.sq_sqrt (by positivity)]

theorem normalized_at_square (f : ℕ → ℝ) (p : ℕ) :
    normalized f (p^2) = f (p^2) / (p:ℝ)^11 := by
  unfold normalized
  rw [Nat.cast_pow, ←pow_mul, Nat.mul_comm 2 11, pow_mul,Real.sqrt_sq (by positivity)]

theorem plus_one (hp : 0 < p) (h : f (p^2) = (f p)^2 - (p:ℝ)^11) :
    (normalized f p)^2 = normalized f (p^2) + 1 := by
  rw [normalized_square,normalized_at_square,h]
  field_simp
  ring

theorem corrected_normalized (hp : 0 < p) (hq : 0 < q) (h : HeckeAt f p q) :
    (normalized f (p*q))^2 =
      (normalized f (p^2) + 1) * (normalized f (q^2) + 1) := by
  rw [normalized_mul h.1,mul_pow,plus_one hp h.2.1,plus_one hq h.2.2]

theorem quotient_formula (hp : 0 < p) (hq : 0 < q) (h : HeckeAt f p q) :
    (f (p*q))^2 / ((p:ℝ)*(q:ℝ))^11 =
      (f (p^2) / (p:ℝ)^11 + 1) * (f (q^2) / (q:ℝ)^11 + 1) := by
  simpa only [normalized_square,normalized_at_square,Nat.cast_mul]
    using corrected_normalized hp hq h

/-- The three consequences of the input prime values. -/
theorem tau_example (h : HeckeAt f 3 11) (h3 : f 3 = 252) (h11 : f 11 = 534612) :
    f 9 = -113643 ∧ f 33 = 134722224 ∧ f 121 = 498319933 := by
  change f (3^2) = _ ∧ f (3*11) = _ ∧ f (11^2) = _
  rw [h.2.1,h.1,h.2.2,h3,h11]
  norm_num

theorem uncorrected_fails (h : HeckeAt f 3 11) (h3 : f 3 = 252) (h11 : f 11 = 534612) :
    f 9 * f 121 = -56630572145919 ∧ (f 33)^2 = 18150077639506176 ∧
      f 9 * f 121 ≠ (f 33)^2 := by
  obtain ⟨e9,e33,e121⟩ := tau_example h h3 h11
  rw [e9,e33,e121]
  norm_num

theorem sigma_example (h : HeckeAt f 3 11) (h3 : f 3 = 1 + 3^11)
    (h11 : f 11 = 1 + 11^11) :
    f 9 = 31381236757 ∧ f 33 = 50542391825574576 ∧ f 121 = 81402749387125072783933 := by
  change f (3^2) = _ ∧ f (3*11) = _ ∧ f (11^2) = _
  rw [h.2.1,h.1,h.2.2,h3,h11]
  norm_num

theorem trace_unique {A B C D σ τ : ℝ} (h : Traces A B σ τ) (g : Traces C D σ τ) :
    A = C ∧ B = D := by
  constructor <;> linarith [h.1,h.2,g.1,g.2]

/-- Solved arithmetic checks at indices 3, 9, 11, 33 and 121 in that order.
The trace interpretation itself is conditional. -/
theorem trace_examples :
    Traces 16954560 16773120 177148 252 ∧
    Traces 2975469665040 2975551488000 31381236757 (-113643) ∧
    Traces 27053330840640 27052945920000 285311670612 534612 ∧
    Traces 4792384327947390720 4792384230947389440 50542391825574576 134722224 ∧
    Traces 7718535658241172276431760 7718535658240813486080000
      81402749387125072783933 498319933 := by
  norm_num [Traces]

/-- A normalized exchange of coordinates with positive gains. -/
def J (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (b * z.2 / Real.sqrt (a*b), a * z.1 / Real.sqrt (a*b))

theorem same_return {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ × ℝ) :
    J a b (J a b z) = z := by
  rcases z with ⟨x,y⟩
  ext <;> simp only [J] <;> field_simp <;> rw [Real.sq_sqrt (by positivity)] <;> ring

theorem crossed_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ × ℝ) :
    J b a (J a b z) = (a/b * z.1,b/a * z.2) := by
  rcases z with ⟨x,y⟩
  ext <;> simp only [J,mul_comm b a] <;> field_simp <;> rw [Real.sq_sqrt (by positivity)] <;> ring

def energy (T u v : ℝ) : ℝ := u^2 + v^2 - T*u*v

def Recurs (T : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n+2) = T * x (n+1) - x n

def Canonical (T : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧ x 1 = T ∧ Recurs T x

variable {T : ℝ} {x : ℕ → ℝ}

theorem invariant (T u v : ℝ) : energy T v (T*v-u) = energy T u v := by
  unfold energy
  ring

theorem constant_energy (h : Recurs T x) (n : ℕ) :
    energy T (x n) (x (n+1)) = energy T (x 0) (x 1) := by
  induction n with
  | zero => rfl
  | succ i ih => rw [h i,invariant,ih]

theorem unit_energy (h : Canonical T x) (n : ℕ) : energy T (x n) (x (n+1)) = 1 := by
  rw [constant_energy h.2.2,h.1,h.2.1]
  unfold energy
  ring

theorem coercive (ht : |T| < 2) (u v : ℝ) :
    0 < 1 - |T|/2 ∧ (1 - |T|/2)*(u^2+v^2) ≤ energy T u v := by
  have c : 2 * |u*v| ≤ u^2+v^2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  have upper : T*u*v ≤ |T| * |u*v| := by
    rw [mul_assoc,←abs_mul]
    exact le_abs_self _
  unfold energy
  exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_left c (abs_nonneg T)]⟩

theorem bounded (ht : |T| < 2) (h : Recurs T x) (n : ℕ) :
    (x n)^2 + (x (n+1))^2 ≤ energy T (x 0) (x 1) / (1-|T|/2) := by
  obtain ⟨p,b⟩ := coercive ht (x n) (x (n+1))
  rw [constant_energy h n,mul_comm] at b
  exact (le_div_iff₀ p).mpr b

theorem reciprocal_roots :
    (2:ℝ)^2 - (5/2)*2 + 1 = 0 ∧
    (1/2:ℝ)^2 - (5/2)*(1/2) + 1 = 0 ∧ (2:ℝ)*(1/2) = 1 := by
  norm_num

/-- The reciprocal polynomial and preserved form alone allow exponential growth. -/
theorem mirror_grows :
    Recurs (5/2) (fun n => (2:ℝ)^n) ∧
    (∀ n : ℕ, energy (5/2) (2^n) (2^(n+1)) = 0) ∧
    ∀ B : ℝ, ∃ n : ℕ, B < 2^n := by
  refine ⟨?_,?_,?_⟩
  · intro n
    simp only [pow_succ]
    ring
  · intro n
    rw [energy,pow_succ]
    ring
  · intro B
    obtain ⟨n,hn⟩ := exists_nat_gt B
    have h : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
    exact ⟨n,hn.trans h⟩

/-- Conditional input for prime powers, separate from the two-prime identities. -/
def PowerLaw (f : ℕ → ℝ) (p : ℕ) : Prop :=
  f 1 = 1 ∧ ∀ n : ℕ,
    f (p^(n+2)) = f p * f (p^(n+1)) - (p:ℝ)^11 * f (p^n)

theorem normalized_power (f : ℕ → ℝ) (p n : ℕ) :
    normalized f (p^n) = f (p^n) / (Real.sqrt ((p:ℝ)^11))^n := by
  unfold normalized
  congr 1
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ p i,Nat.cast_mul,mul_pow,Real.sqrt_mul (by positivity),ih,
      pow_succ (Real.sqrt _) i]

theorem power_recurrence (hp : 0 < p) (h : PowerLaw f p) :
    Canonical (normalized f p) (fun n => normalized f (p^n)) := by
  refine ⟨by simp [normalized,h.1],by simp,?_⟩
  intro n
  simp only [normalized_power]
  rw [h.2,normalized]
  have ht : 0 < Real.sqrt ((p:ℝ)^11) := by positivity
  generalize hg : Real.sqrt ((p:ℝ)^11) = t at *
  have e : t^2 = (p:ℝ)^11 := by rw [←hg,Real.sq_sqrt (by positivity)]
  rw [← e,pow_add,pow_succ]
  field_simp
  ring

theorem parameter_lt_two (hp : 0 < p) :
    |normalized f p| < 2 ↔ (f p)^2 < 4*(p:ℝ)^11 := by
  have nonneg : 0 ≤ |normalized f p| := abs_nonneg _
  have eq : |normalized f p| < 2 ↔ |normalized f p|^2 < 4 := by
    constructor <;> intro h <;> nlinarith
  rw [eq,sq_abs,normalized_square,div_lt_iff₀ (by positivity)]

theorem tau_parameters (h3 : f 3 = 252) (h11 : f 11 = 534612) :
    |normalized f 3| < 2 ∧ |normalized f 11| < 2 := by
  rw [parameter_lt_two (by decide : 0 < 3),parameter_lt_two (by decide : 0 < 11),h3,h11]
  norm_num

theorem sigma_parameter (hp : 1 < p) (h : f p = 1+(p:ℝ)^11) :
    2 < normalized f p := by
  have g : (1:ℝ) < p := by exact_mod_cast hp
  have b : (1:ℝ) < (p:ℝ)^11 := one_lt_pow₀ g (by decide)
  have s := Real.sq_sqrt (show 0 ≤ (p:ℝ)^11 by positivity)
  rw [normalized,h,lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (show Real.sqrt ((p:ℝ)^11)-1 ≠ 0 by
      intro e
      rw [sub_eq_zero.mp e] at s
      linarith)]

private theorem no_descent (u : ℕ → ℝ) (pos : ∀ n, 0 ≤ u n)
    {δ : ℝ} (hd : 0 < δ) (down : ∀ n, u (n+1) + δ ≤ u n) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (u 0 / δ)
  have upper (m : ℕ) : u m + m * δ ≤ u 0 := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [down i]
  linarith [(div_lt_iff₀ hd).mp hn,upper n,pos n]

/-- A nonnegative tail with T < 2 has decreasing first differences.
A strictly negative first difference would force a negative term. -/
private theorem slopes (ht : T < 2) (hr : Recurs T x) (pos : ∀ n, 0 ≤ x n)
    (i : ℕ) : x i ≤ x (i+1) := by
  by_contra! lt
  apply no_descent (fun n => x (i+n)) (fun _ => pos _) (sub_pos.mpr lt)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have low := mul_le_mul_of_nonneg_right ht.le (pos (i+n+1))
    change x (i+n+2) + (x i - x (i+1)) ≤ x (i+n+1)
    change x (i+n+1) + (x i - x (i+1)) ≤ x (i+n) at ih
    linarith [hr (i+n)]

/-- A positive term followed only by nonnegative terms would force a fixed
decrement in every succeeding first difference, contradicting monotonicity. -/
private theorem nonnegative_zero (ht : T < 2) (hr : Recurs T x) (pos : ∀ n, 0 ≤ x n)
    (i : ℕ) : x i = 0 := by
  have mono := slopes ht hr pos
  by_contra ne
  have step : 0 < (2-T)*x i := mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne (pos i) (Ne.symm ne))
  apply no_descent (fun n => x (i+n+1) - x (i+n)) (fun _ => sub_nonneg.mpr (mono _)) step
  intro n
  have l : x i ≤ x (i+n+1) := (monotone_nat_of_le_succ mono) (by omega)
  change x (i+n+2) - x (i+n+1) + (2-T)*x i ≤ x (i+n+1) - x (i+n)
  linarith [hr (i+n),mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht.le)]

private theorem negative_later (ht : T < 2) (hr : Recurs T x)
    (unit : ∀ n, energy T (x n) (x (n+1)) = 1) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ x n < 0 := by
  by_contra! pos
  have z := nonnegative_zero (x := fun i => x (m+i)) ht
    (fun n => hr (m+n)) (fun n => pos (m+n) (by omega))
  have e := unit m
  change ∀ n, x (m+n) = 0 at z
  rw [show x m = 0 from z 0,z 1] at e
  norm_num [energy] at e

theorem signs_later (ht : T < 2) (h : Canonical T x) (m : ℕ) :
    (∃ i : ℕ, m ≤ i ∧ x i < 0) ∧ (∃ j : ℕ, m ≤ j ∧ 0 < x j) := by
  refine ⟨negative_later ht h.2.2 (unit_energy h) m,?_⟩
  have hr : Recurs T (fun n => -x n) := by
    intro n
    change -(x (n+2)) = T*(-x (n+1)) - (-x n)
    rw [h.2.2 n]
    ring
  have e (n : ℕ) : energy T (-x n) (-x (n+1)) = 1 := by
    rw [←unit_energy h n]
    unfold energy
    ring
  obtain ⟨j,hj,lt⟩ := negative_later ht hr e m
  exact ⟨j,hj,neg_neg_iff_pos.mp lt⟩

theorem canonical_growth (ht : 2 ≤ T) (h : Canonical T x) (n : ℕ) :
    (n:ℝ) + 1 ≤ x n ∧ x n + 1 ≤ x (n+1) := by
  induction n with
  | zero => rw [h.1,h.2.1]; norm_num; exact ht
  | succ n ih =>
    rw [Nat.cast_succ,h.2.2 n]
    have pos : 0 ≤ x (n+1) := by linarith [ih.1,ih.2,Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith [ih.1,ih.2,mul_le_mul_of_nonneg_right ht pos]

/-- The normalization denominator is positive, so both signs
transfer back to the original prime-power coefficients. -/
theorem power_signs (hp : 0 < p) (h : PowerLaw f p) (ht : normalized f p < 2) (m : ℕ) :
    (∃ i : ℕ, m ≤ i ∧ f (p^i) < 0) ∧ (∃ j : ℕ, m ≤ j ∧ 0 < f (p^j)) := by
  obtain ⟨⟨i,hi,l⟩,j,hj,g⟩ := signs_later ht (power_recurrence hp h) m
  rw [normalized_power,div_lt_iff₀ (by positivity),zero_mul] at l
  rw [normalized_power,lt_div_iff₀ (by positivity),zero_mul] at g
  exact ⟨⟨i,hi,l⟩,j,hj,g⟩

theorem sigma_growth (hp : 1 < p) (h : PowerLaw f p) (e : f p = 1+(p:ℝ)^11)
    (n : ℕ) : (n:ℝ) + 1 ≤ normalized f (p^n) ∧ 0 < f (p^n) := by
  have gt : 0 < p := by omega
  have lower := (canonical_growth (sigma_parameter hp e).le (power_recurrence gt h) n).1
  refine ⟨lower,?_⟩
  have pos : 0 < normalized f (p^n) := (by positivity : 0 < (n:ℝ)+1).trans_le lower
  rwa [normalized_power,lt_div_iff₀ (by positivity),zero_mul] at pos

theorem canonical_cap (ht : |T| < 2) (h : Canonical T x) (n : ℕ) :
    |x n| ≤ 2 / Real.sqrt (4-T^2) := by
  have d : 0 < 4-T^2 := by nlinarith [sq_abs T,abs_nonneg T]
  have e := unit_energy h n
  unfold energy at e
  have m : (x n)^2 * (4-T^2) ≤ 4 := by
    nlinarith [sq_nonneg (2*x (n+1) - T*x n)]
  have m' : (|x n| * Real.sqrt (4-T^2))^2 ≤ 4 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt d.le]
    exact m
  rw [le_div_iff₀ (Real.sqrt_pos.mpr d)]
  nlinarith

private theorem upper_exclusion (ht : 2 ≤ T) (h : Canonical T x) (C : ℝ) :
    ∃ n, C < |x n| := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact ⟨n,by linarith [(canonical_growth ht h n).1,le_abs_self (x n)]⟩

/-- For initial values 1,T the strict parameter range is also necessary.
At either endpoint the canonical solution already has linear growth. -/
theorem bounded_iff (h : Canonical T x) :
    (∃ C : ℝ, ∀ n, |x n| ≤ C) ↔ |T| < 2 := by
  constructor
  · rintro ⟨C,c⟩
    rw [abs_lt]
    constructor
    · by_contra! bad
      have neg : Canonical (-T) (fun n => (-1:ℝ)^n * x n) := by
        refine ⟨by simp [h.1],by simp [h.2.1],?_⟩
        intro n
        simp only [pow_succ,h.2.2 n]
        ring
      obtain ⟨n,lt⟩ := upper_exclusion (by linarith : 2 ≤ -T) neg C
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at lt
      exact (c n).not_gt lt
    · by_contra! bad
      obtain ⟨n,lt⟩ := upper_exclusion bad h C
      exact (c n).not_gt lt
  · exact fun ht => ⟨_,canonical_cap ht h⟩

end TriOctagon.SRGShellHecke
end
