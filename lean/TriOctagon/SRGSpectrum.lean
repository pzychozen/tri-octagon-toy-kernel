module

public import TriOctagon.OriginsComparison
public import TriOctagon.OriginsCircles
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Two signed limits and a conditional harmonic probe

The underlying unit-cycle eigenvalues and cubic trace are those of
Tri-Octagon's ring estimates. The half-cylinder extension below is an extra
measurement rule, separate from both the discrete cycle and the calibration.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SRGSpectrum
open Filter Topology Real MeasureTheory Finset
open RingEstimate

/-- The two arcs have resistances t and 1-t in parallel. -/
def resistance (t : ℝ) := t * (1-t)
def meanResistance (n : ℕ) := (∑ k ∈ range n, resistance ((k:ℝ)/n)) / n

private def weight (n k : ℝ) := k * (n-k)

private theorem sum_weight (n : ℕ) :
    (∑ k ∈ range n, weight n k) = ((n:ℝ)^3 - n) / 6 := by
  let f (k : ℕ) := (n:ℝ)*k*(k-1)/2 - (k:ℝ)*(k-1)*(2*k-1)/6
  have step (k : ℕ) : weight n k = f (k+1) - f k := by
    unfold f weight
    push_cast
    ring
  simp_rw [step]
  rw [sum_range_sub]
  unfold f
  push_cast
  ring

/-- The mean uses all relative displacements, including zero. -/
theorem finite_mean {n : ℕ} (hn : 0 < n) :
    meanResistance n = (1 - ((n:ℝ)⁻¹)^2)/6 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have w (k : ℕ) : resistance ((k:ℝ)/n) = weight n k / (n:ℝ)^2 := by
    unfold resistance weight
    field_simp
  unfold meanResistance
  simp_rw [w]
  rw [← sum_div,sum_weight]
  field_simp

theorem mean_limit : Tendsto meanResistance atTop (𝓝 (1/6)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lim := ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.pow 2)).div_const 6
  norm_num at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [inv_pow] using (finite_mean hn).symm

/-- A real decay rate, normalized to unit incoming flux. -/
def mode (s y : ℝ) := exp (-s*y) / s

theorem mode_derivative {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (mode s) (-exp (-s*y)) y := by
  have h := (((hasDerivAt_id' y).const_mul (-s)).exp).div_const s
  convert h using 1
  · rfl
  · field_simp

theorem neumann {s : ℝ} (hs : 0 < s) : -deriv (mode s) 0 = 1 := by
  rw [(mode_derivative hs 0).deriv]
  simp

/-- The separated mode satisfies the half-cylinder harmonic equation. -/
theorem harmonic {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (deriv (mode s)) (s^2 * mode s y) y := by
  have df : deriv (mode s) = fun z => -exp (-s*z) := funext fun z => (mode_derivative hs z).deriv
  rw [df]
  convert ((hasDerivAt_id' y).const_mul (-s)).exp.neg using 1
  unfold mode
  field_simp

private theorem square_mode (s y : ℝ) :
    mode s y ^ 2 = exp ((-2*s)*y) / s^2 := by
  rw [mode,div_pow,sq,← Real.exp_add]
  ring_nf

theorem integrable_mode {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y => mode s y ^ 2) (Set.Ioi 0) := by
  simp_rw [square_mode]
  exact (integrableOn_exp_mul_Ioi (by linarith : -2*s < 0) 0).div_const _

theorem mass_mode {s : ℝ} (hs : 0 < s) :
    2 * (∫ y : ℝ in Set.Ioi 0, mode s y ^ 2) = (s⁻¹)^3 := by
  simp_rw [square_mode]
  rw [integral_div, integral_exp_mul_Ioi (by linarith : -2*s < 0),mul_zero,Real.exp_zero]
  field_simp

def rate (n j : ℕ) := √(eigenvalue 1 n (j+1))

theorem rate_pos {n j : ℕ} (hj : j ∈ range (n-1)) : 0 < rate n j := by
  have ht := mem_range.mp hj
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : ((j+1:ℕ):ℝ) < n := by exact_mod_cast (show j+1 < n by omega)
  have hs : 0 < sin (π*((j+1:ℕ):ℝ)/n) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hk pi_pos
  unfold rate eigenvalue
  positivity

def mass (n : ℕ) :=
  2 * (∫ y : ℝ in Set.Ioi 0, ∑ j ∈ range (n-1), mode (rate n j) y ^ 2)

/-- Integrating the squared field on two identical sides gives the cubic trace. -/
theorem mass_cubic (n : ℕ) : mass n = RingEstimate.trace 1 n := by
  rw [mass,integral_finsetSum,Finset.mul_sum,trace_spectrum (by norm_num : (0:ℝ) < 1)]
  · exact sum_congr rfl fun _ h => mass_mode (rate_pos h)
  · exact fun _ h => integrable_mode (rate_pos h)

theorem mass_limit : Tendsto mass atTop (𝓝 (Digits.zetaThree/(4*π^3))) := by
  rw [show mass = RingEstimate.trace 1 by funext n; exact mass_cubic n]
  simpa using RingEstimate.limit (by norm_num : (0:ℝ) < 1)

/-- The prefactor is adopted separately. -/
def calibration := 4*π^2/(exp 1 * Digits.phi)

theorem calibrated_limit :
    Tendsto (fun n => calibration * mass n) atTop (𝓝 Digits.gamma) := by
  have hφ : 0 < Digits.phi := by linarith [Digits.phi_bounds.1]
  have he : calibration * (Digits.zetaThree/(4*π^3)) = Digits.gamma := by
    unfold calibration Digits.gamma Digits.product
    field_simp
  rw [← he]
  exact mass_limit.const_mul _


/-! ### A finite cosine transform of the resistance polynomial -/

def angle (n j : ℕ) := π * j / n
def wave (n j k : ℕ) := cos (2 * angle n j * k)

private theorem wave_swap (n j k : ℕ) : wave n j k = wave n k j := by
  unfold wave angle
  congr 1
  ring

private theorem angle_pos {n j : ℕ} (hj : 0 < j) (jn : j < n) :
    0 < sin (angle n j) := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have jp' : (j:ℝ) < n := by exact_mod_cast jn
  have np := jp.trans jp'
  unfold angle
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ np]
  exact mul_lt_mul_of_pos_left jp' pi_pos

private theorem orthogonal {n j : ℕ} (hj : 0 < j) (jn : j < n) :
    ∑ k ∈ range n, wave n j k = 0 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (hj.trans jn)
  have hs := sin_mul_sum_cos n (2*angle n j) 0
  simp only [add_zero] at hs
  rw [show 2*angle n j/2 = angle n j by ring,
    show (n:ℝ)*(2*angle n j)/2 = j*π by unfold angle; field_simp,
    sin_nat_mul_pi,zero_mul] at hs
  exact (mul_eq_zero.1 hs).resolve_left (angle_pos hj jn).ne'

private theorem transform {n j : ℕ} (hj : 0 < j) (jn : j < n) :
    (∑ k ∈ range n, weight n k * wave n j k) = -(n:ℝ)/(2*sin (angle n j)^2) := by
  let q := angle n j
  have np : 0 < (n:ℝ) := by exact_mod_cast (hj.trans jn)
  have sp : 0 < sin q := angle_pos hj jn
  -- Consecutive differences of this expression give the discrete summation by parts.
  let f (k : ℕ) := weight n k * cos (2*q*((k:ℝ)-1)) - weight n ((k:ℝ)-1) * wave n j k
  have step (k : ℕ) : f (k+1) - f k =
      4*(sin q)^2 * (weight n k * wave n j k) - 2 * wave n j k := by
    dsimp only [f,wave,weight]
    change _ = 4*(sin (angle n j))^2 * _ - _
    unfold q
    push_cast
    rw [add_sub_cancel_right,
      show 2 * angle n j * ((k:ℝ)+1) = 2 * angle n j * k + 2 * angle n j by ring,
      show 2 * angle n j * ((k:ℝ)-1) = 2 * angle n j * k - 2 * angle n j by ring,
      cos_add,cos_sub,cos_two_mul',show cos (angle n j)^2 = 1 - sin (angle n j)^2 by
        linarith [sin_sq_add_cos_sq (angle n j)]]
    ring
  have endpoint : f n - f 0 = -2*n := by
    have wn : wave n j n = 1 := by
      unfold wave angle
      rw [show 2*(π*j/n)*n = (j:ℝ)*(2*π) by field_simp,cos_nat_mul_two_pi]
    have w0 : wave n j 0 = 1 := by simp [wave]
    dsimp only [f]
    rw [wn,w0]
    unfold weight
    push_cast
    ring
  have tot := sum_range_sub f n
  simp_rw [step] at tot
  rw [sum_sub_distrib,← mul_sum,← mul_sum,orthogonal hj jn,endpoint] at tot
  change _ = -(n:ℝ)/(2*sin q^2)
  rw [eq_div_iff (by positivity)]
  linarith

private theorem transformed_sum {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range (n-1), ∑ k ∈ range n, weight n k * wave n (j+1) k) =
      -((n:ℝ)^3 - n)/6 := by
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range n, -(weight n k) := by
      refine sum_congr rfl fun k hk => ?_
      by_cases kz : k = 0
      · simp [kz,weight]
      rw [← mul_sum]
      have eq := orthogonal (Nat.pos_of_ne_zero kz) (mem_range.mp hk)
      have eq' : (∑ j ∈ range (n-1), wave n k (j+1)) + 1 = 0 := by
        have h := sum_range_succ' (wave n k) (n-1)
        rw [Nat.sub_add_cancel hn,eq,show wave n k 0 = 1 by simp [wave]] at h
        exact h.symm
      have ew : (∑ j ∈ range (n-1), wave n (j+1) k) = -1 := by
        apply Eq.trans (sum_congr rfl (fun i _ => wave_swap n (i+1) k))
        linarith
      rw [ew]
      ring
    _ = _ := by rw [sum_neg_distrib,sum_weight]; ring

/-- Boundary mass of the flux-normalized extension, without the constant mode. -/
def boundary (n : ℕ) := ∑ j ∈ range (n-1), mode (rate n j) 0 ^ 2

theorem boundary_trace (n : ℕ) :
    boundary n = ∑ j ∈ range (n-1), (eigenvalue 1 n (j+1))⁻¹ := by
  refine sum_congr rfl fun j _ => ?_
  have hn : 0 ≤ eigenvalue 1 n (j+1) := by unfold eigenvalue; positivity
  rw [mode,mul_zero,exp_zero,one_div,inv_pow,rate,Real.sq_sqrt hn]

/-- The exact zero-excluded inverse trace on every finite unit cycle. -/
theorem finite_boundary {n : ℕ} (hn : 0 < n) :
    boundary n = (1-((n:ℝ)⁻¹)^2)/12 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have one (j : ℕ) (hj : j ∈ range (n-1)) :
      (eigenvalue 1 n (j+1))⁻¹ =
        (-1/(2*(n:ℝ)^3)) * ∑ k ∈ range n, weight n k * wave n (j+1) k := by
    have lt : j+1 < n := by have := mem_range.mp hj; omega
    have sp := angle_pos (Nat.succ_pos _) lt
    rw [transform (Nat.succ_pos _) lt,eigenvalue,div_one]
    unfold angle at *
    field_simp
  rw [boundary_trace,sum_congr rfl one,← mul_sum,transformed_sum hn]
  field_simp
  ring


theorem mean_boundary {n : ℕ} (hn : 0 < n) : meanResistance n = 2 * boundary n := by
  rw [finite_mean hn,finite_boundary hn]
  ring

theorem boundary_limit : Tendsto boundary atTop (𝓝 (1/12)) := by
  have h := mean_limit.div_const 2
  rw [show (1:ℝ)/6/2 = 1/12 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mean_boundary hn]
  ring

/-- Only the *subtracted* Dirichlet-to-Neumann trace has the negative limit. -/
def remainder (n : ℕ) :=
  1/(4*π) * (∑ k ∈ range n, √(eigenvalue 1 n k)) - (n:ℝ)^2/π^2

open OriginsProbe

theorem remainder_eq {n : ℕ} (hn : 1 < n) : remainder n = Cycle.sum n - Cycle.bulk n := by
  rw [remainder,Cycle.from_spectrum hn,Cycle.bulk_eq hn]

theorem remainder_limit : Tendsto remainder atTop (𝓝 (-1/12)) := by
  apply Cycle.finite_limit.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (remainder_eq hn).symm

theorem signed_gap_limit :
    Tendsto (fun n => boundary n - remainder n) atTop (𝓝 (1/6)) := by
  simpa only [show (1:ℝ)/12 - -1/12 = 1/6 by norm_num] using boundary_limit.sub remainder_limit

/-- The same limit expressed with a specific equilateral reference geometry. -/
theorem triangle_gap {a x y r : ℝ} (ha : 0 < a) (h : Both a a x y)
    (area : a*y/2 = 3*a*r/2) :
    (r/a)^2 = 1/12 ∧
    Tendsto (fun n => boundary n - remainder n) atTop (𝓝 (2*(r/a)^2)) := by
  have hr := (inradius ha h area).2.1
  refine ⟨hr,?_⟩
  rw [hr,show (2:ℝ)*(1/12) = 1/6 by norm_num]
  exact signed_gap_limit

private theorem cot_bounds {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (hs : 0 < sin x) :
    1-x^2/3-x^4/10 < x*(cos x/sin x) ∧ x*(cos x/sin x) < 1-x^2/3 := by
  have ax : |x| ≤ 1 := by rwa [abs_of_pos hx]
  have es := Real.abs_sin_sub_sum_range_le ax 2
  have ec := Real.abs_cos_sub_sum_range_le ax 2
  norm_num [sum_range_succ,Nat.factorial,abs_of_pos hx] at es ec
  have su : sin x ≤ x-x^3/6+x^5/120 := by linarith [(abs_le.mp es).2]
  have cu : cos x ≤ 1-x^2/2+x^4/24 := by linarith [(abs_le.mp ec).2]
  have sl := Real.sin_ge_sub_cube hx.le
  have cl := Real.one_sub_sq_div_two_le_cos (x:=x)
  have le2 : x^2 ≤ 1 := pow_le_one₀ hx.le h1
  have le4 : x^4 ≤ 1 := pow_le_one₀ hx.le h1
  rw [← mul_div_assoc, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor
  · calc
      _ ≤ (1-x^2/3-x^4/10)*(x-x^3/6+x^5/120) :=
        mul_le_mul_of_nonneg_left su (by linarith)
      _ < x*(1-x^2/2) := by
        have le7 : x^7 ≤ x^5 := by
          rw [show 7=5+2 by decide,pow_add]
          exact mul_le_of_le_one_right (by positivity) le2
        linarith [show 0 < x^5 by positivity,show 0 < x^9 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left cl hx.le
  · calc
      _ ≤ x*(1-x^2/2+x^4/24) := mul_le_mul_of_nonneg_left cu hx.le
      _ < (1-x^2/3)*(x-x^3/6) := by linarith [show 0 < x^5 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left sl (by linarith)

theorem finite_remainder {n : ℕ} (hn : 1 < n) :
    -1/12 - π^2/(160*(n:ℝ)^2) < remainder n ∧ remainder n < -1/12 := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have np : 0 < (n:ℝ) := by linarith
  let x := Cycle.angle n
  have xp : 0 < x := (Cycle.interior hn).1
  have x1 : x ≤ 1 := by
    unfold x Cycle.angle
    rw [div_le_iff₀ (by positivity)]
    linarith [pi_lt_four]
  have eq : remainder n = (x*(cos x/sin x)-1)/(4*x^2) := by
    rw [remainder_eq hn,Cycle.sum_eq hn,Cycle.bulk_eq hn]
    unfold x Cycle.angle
    field_simp
    ring
  have hi := cot_bounds xp x1 (Cycle.above_zero hn)
  rw [eq,show π^2/(160*(n:ℝ)^2) = x^2/40 by unfold x Cycle.angle; ring,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [hi.1,hi.2]

/-- The sixth occurs only as a limit for this pair of trace operations. -/
theorem finite_signed_gap {n : ℕ} (hn : 1 < n) :
    1/6 - 1/(12*(n:ℝ)^2) < boundary n - remainder n ∧
      boundary n - remainder n < 1/6 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have b : boundary n = 1/12 - 1/(12*(n:ℝ)^2) := by
    rw [finite_boundary (by omega)]
    field_simp
  have le : π^2/(160*(n:ℝ)^2) < 1/(12*(n:ℝ)^2) := by
    field_simp
    nlinarith [pi_lt_d6,pi_pos]
  have h := finite_remainder hn
  constructor <;> linarith [h.1,h.2]


/-! ### The resistance is the squared separation of translated boundary fields -/

/-- The factor 2(1-cos θ) is the squared chord of a unit Fourier phase. -/
def separation (n k : ℕ) :=
  ∑ j ∈ range (n-1), 2*(1-wave n (j+1) k) * (eigenvalue 1 n (j+1))⁻¹

theorem separation_chord (n k : ℕ) :
    separation n k =
      ∑ j ∈ range (n-1),
        ((cos (2 * angle n (j+1) * k) - 1)^2 + sin (2 * angle n (j+1) * k)^2)
          * mode (rate n j) 0 ^ 2 := by
  refine sum_congr rfl fun j _ => ?_
  have hn : 0 ≤ eigenvalue 1 n (j+1) := by unfold eigenvalue; positivity
  rw [mode,mul_zero,exp_zero,one_div,inv_pow,rate,Real.sq_sqrt hn]
  unfold wave
  congr 1
  linarith [Real.sin_sq_add_cos_sq (2*angle n (j+1)*k)]

private theorem separation_step {n k : ℕ} (hk : k+1 < n) :
    separation n (k+2) + separation n k - 2*separation n (k+1) = -2/(n:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (∑ j ∈ range (n-1), wave n (j+1) (k+1)) = -1 := by
    apply Eq.trans (sum_congr rfl (fun i _ => wave_swap n (i+1) (k+1)))
    have h := sum_range_succ' (wave n (k+1)) (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),orthogonal (Nat.succ_pos _) hk,
      show wave n (k+1) 0 = 1 by simp [wave]] at h
    linarith
  rw [show -2/(n:ℝ)^2 = 2/(n:ℝ)^2 * (-1) by ring,← he, Finset.mul_sum]
  unfold separation
  rw [← sum_add_distrib, Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  let q := angle n (j+1)
  have lt : j+1 < n := by have := mem_range.mp hj; omega
  have sp : 0 < sin q := angle_pos (Nat.succ_pos _) lt
  have shift : wave n (j+1) (k+2) + wave n (j+1) k =
      2 * wave n (j+1) (k+1) * (1 - 2*sin q^2) := by
    unfold wave
    have h1 : 2*angle n (j+1)*((k+2:ℕ):ℝ) = 2*q*((k+1:ℕ):ℝ)+2*q := by
      unfold q
      push_cast
      ring
    have h2 : 2*angle n (j+1)*k = 2*q*((k+1:ℕ):ℝ)-2*q := by
      unfold q
      push_cast
      ring
    rw [h1,h2,cos_add,cos_sub,cos_two_mul',
      show cos q ^ 2 = 1-sin q^2 by linarith [Real.sin_sq_add_cos_sq q]]
    unfold q
    ring
  rw [show eigenvalue 1 n (j+1) = (2*n:ℝ)^2 * sin q ^ 2 by rw [eigenvalue,div_one]; rfl]
  field_simp
  linear_combination -shift

/-- The boundary displacement is fixed by its second difference and the
zero values at both ends of a complete turn. -/
theorem separation_resistance {n k : ℕ} (np : 0 < n) (hk : k ≤ n) :
    separation n k = resistance ((k:ℝ)/n) := by
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have endp : separation n n = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have wz : wave n (j+1) n = 1 := by
      unfold wave angle
      rw [show 2*(π*((j+1:ℕ):ℝ)/n)*n = ((j+1:ℕ):ℝ)*(2*π) by field_simp,cos_nat_mul_two_pi]
    rw [wz]
    ring
  have sol (i : ℕ) (hi : i ≤ n) :
      separation n i = i * separation n 1 - (i:ℝ)*(i-1)/(n:ℝ)^2 := by
    induction i using Nat.twoStepInduction with
    | zero => simp [separation,wave]
    | one => simp
    | more i ih ih' =>
      have st := separation_step (n:=n) (k:=i) (by omega)
      rw [ih (by omega),ih' (by omega)] at st
      push_cast at st ⊢
      linear_combination st
  have init : separation n 1 = ((n:ℝ)-1)/(n:ℝ)^2 := by
    have e := sol n le_rfl
    rw [endp] at e
    field_simp at e ⊢
    linarith
  rw [sol k hk,init,resistance]
  field_simp
  ring


/-! ### A change of sampling rule changes the distance comparison -/

/-- Independent uniform draws include the three diagonal pairs of zero distance. -/
def tripleMean (a b c : ℝ) := 2*(resistance a + resistance b + resistance c)/9

theorem triple_deficit {a b c : ℝ} (h : a+b+c = 1) :
    4/27 - tripleMean a b c =
      2*((a-1/3)^2 + (b-1/3)^2 + (c-1/3)^2)/9 := by
  unfold tripleMean resistance
  linarith

theorem triple_max {a b c : ℝ} (h : a+b+c = 1) :
    tripleMean a b c ≤ 4/27 ∧
    (tripleMean a b c = 4/27 ↔ a = 1/3 ∧ b = 1/3 ∧ c = 1/3) := by
  have d := triple_deficit h
  have ha := sq_nonneg (a-1/3)
  have hb := sq_nonneg (b-1/3)
  have hc := sq_nonneg (c-1/3)
  refine ⟨by linarith,?_⟩
  constructor
  · intro eq
    have ht {x : ℝ} (hx : (x-1/3)^2 = 0) : x = 1/3 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact ⟨ht (by linarith),ht (by linarith),ht (by linarith)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [tripleMean,resistance]

/-- Three distinct pairs among the lifts -t, 0, t. A separation of 1/2 would
identify the two outer sites on the unit circle and is excluded. -/
theorem distinct_mean {t : ℝ} (ht : t < 1/2) :
    (2*resistance t + resistance (2*t))/3 = 1/6 ↔ t = 1/6 := by
  unfold resistance
  constructor
  · intro h
    have z : (t-1/6)*(t-1/2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ht.ne))
  · rintro rfl
    norm_num

private theorem no_three_square (a n : ℕ) (hn : 0 < n) : a^2 ≠ 3*n^2 := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro e
    have da := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ a^2 from ⟨n^2,e⟩)
    obtain ⟨b,rfl⟩ := da
    have h : n^2 = 3*b^2 := by nlinarith
    have bp : 0 < b := by nlinarith
    have bl : b < n := by nlinarith
    exact ih b bl n bp h

/-- An individual resistance distance cannot be 1/6 on any finite
regular cycle. Clearing denominators gives an impossible square. -/
theorem no_discrete_sixth {n : ℕ} (hn : 0 < n) (k : ℕ) :
    resistance ((k:ℝ)/n) ≠ 1/6 := by
  intro e
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold resistance at e
  field_simp at e
  by_cases h : 2*k ≤ n
  · apply no_three_square (3*(n-2*k)) n hn
    have eq : ((3*(n-2*k) : ℕ):ℝ)^2 = 3*(n:ℝ)^2 := by
      rw [Nat.cast_mul,Nat.cast_sub h]
      push_cast
      linarith
    exact_mod_cast eq
  · apply no_three_square (3*(2*k-n)) n hn
    have eq : ((3*(2*k-n) : ℕ):ℝ)^2 = 3*(n:ℝ)^2 := by
      rw [Nat.cast_mul,Nat.cast_sub (le_of_not_ge h)]
      push_cast
      linarith
    exact_mod_cast eq

/-- The same normal decay with unit boundary value instead of unit flux
gives a first inverse power rather than a third. -/
theorem unit_value_mass {s : ℝ} (hs : 0 < s) :
    2 * (∫ y : ℝ in Set.Ioi 0, exp (-s*y) ^ 2) = s⁻¹ := by
  have h (y : ℝ) : exp (-s*y) ^ 2 = exp ((-2*s)*y) := by
    rw [sq,← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_exp_mul_Ioi (by linarith : -2*s < 0),mul_zero,Real.exp_zero]
  field_simp

theorem decay {s : ℝ} (hs : 0 < s) : Tendsto (mode s) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hs) tendsto_id)
  unfold mode
  simpa only [zero_div,Function.comp_def,id_eq] using h.div_const s

/-- If the target is fixed beforehand, there is only one constant multiplier.
This does not independently select the target. -/
theorem calibration_unique (c : ℝ) :
    Tendsto (fun n => c * mass n) atTop (𝓝 Digits.gamma) ↔ c = calibration := by
  constructor
  · intro h
    have hc := tendsto_nhds_unique (mass_limit.const_mul c) h
    have hd := tendsto_nhds_unique (mass_limit.const_mul calibration) calibrated_limit
    have hz : 0 < Digits.zetaThree := by linarith [Digits.zeta_bounds.1]
    exact mul_right_cancel₀ (by positivity : Digits.zetaThree/(4*π^3) ≠ 0) (hc.trans hd.symm)
  · rintro rfl
    exact calibrated_limit

end TriOctagon.SRGSpectrum
