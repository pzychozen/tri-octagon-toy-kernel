module

public import Std

/-!
# Variable amplitudes and the energy of fifth differences

The energy bound assumes a certificate on each coordinate line.
Integer certificates for recorded windows and analytic arithmetic bounds
are separate inputs. The sums here range over finite orthogonal banks.
-/

@[expose] public section
namespace TriOctagon.SRGDMoving
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def fd (a b c d e f : R) : R := a - 5*b + 10*c - 10*d + 5*e - f

def rough (a b c d e f : R) : R :=
  252*a - 420*b + 240*c - 90*d + 20*e - 2*f

-- Contract both slots of a symmetric 6 by 6 Toeplitz block with the fifth difference.
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem toeplitz_fifth (a b c d e f : R) :
    fd (fd a b c d e f) (fd b a b c d e) (fd c b a b c d)
       (fd d c b a b c) (fd e d c b a b) (fd f e d c b a) =
    rough a b c d e f := by
  unfold fd rough
  grind

-- Coefficients can change sign independently on every tick.
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_line (x y u v a b : R) :
    (a*x)*(b*u)+(a*y)*(b*v) = a*b*(x*u+y*v) := by grind

theorem nonneg_sq (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hx : 0 ≤ -x := by grind
    have h2 := OrderedRing.mul_nonneg hx hx
    grind

theorem edge_budget (a b x y : R) (lo : -a ≤ b) (hi : b ≤ a) :
    0 ≤ a*x*x + 2*b*x*y + a*y*y := by
  have h1 := OrderedRing.mul_nonneg (a := a+b) (b := (x+y)*(x+y)) (by grind) (nonneg_sq _)
  have h2 := OrderedRing.mul_nonneg (a := a-b) (b := (x-y)*(x-y)) (by grind) (nonneg_sq _)
  grind

-- Finite orthogonal banks, with an arbitrary list of labels (including repeats).
def total {ι : Type} (f : ι → R) : List ι → R
  | [] => 0
  | i::is => f i + total f is

theorem sum_bounds {ι : Type} (f g : ι → R) (L : R) (h : ∀ i, f i ≤ L*g i)
    (xs : List ι) : total f xs ≤ L * total g xs := by
  induction xs with
  | nil => unfold total; grind
  | cons i is ih =>
    simp only [total]
    have z := h i
    grind

theorem energy_limit (native extra cost p : R)
    (work : native ≤ 2097152*cost) (pos : 0 ≤ extra)
    (balance : cost + extra = 10*p) (cap : 100000000000*p < 3810) :
    1000*native < 54*15 := by grind

theorem impossible_full (cost p : R)
    (work : 15 ≤ 2097152*cost)
    (balance : cost = 10*p) (cap : 100000000000*p < 3810) : False := by grind

-- Mixing two real channels with a fixed sign matrix of squared gain 2.
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem two_channels (x y u v : R) :
    (x+y)*(u+v)+(x-y)*(u-v) = 2*(x*u+y*v) := by grind

-- A time-dependent isometry moving by at most 2/100000 per step cannot repair
-- the fifth difference. Its five-step triangle error is bounded by 30 times that.
theorem slow_motion (q a b δ : R) (native : 15 ≤ 2097152*q)
    (triangle : q ≤ 10*(a+b)*(a+b)) (ha : 0 ≤ a) (ha' : 5000*a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 30*δ) (small : 100000*δ ≤ 2) : False := by
  have h : 1250*(a+b) ≤ 1 := by grind
  have t := OrderedRing.mul_nonneg (a := 1-1250*(a+b)) (b := 1+1250*(a+b))
    (by grind) (by grind)
  grind

theorem certified_bank {ι : Type} (xs : List ι) (energy cost : ι → R)
    (perLine : ∀ i, energy i ≤ 2097152*cost i)
    (closed : total energy xs = 15) (p : R)
    (target : total cost xs = 10*p) (bound : 100000000000*p < 3810) : False := by
  have h := sum_bounds energy cost 2097152 perLine xs
  rw [closed] at h
  exact impossible_full _ _ h target bound


/-- Outward-rounded bounds on normalized lags one through six, scaled
by 10^18. These are explicit inputs to the next theorem. -/
def Enclosed (b c d e f g : R) : Prop :=
  992858948494740177 ≤ 1000000000000000000*b ∧ 1000000000000000000*b ≤ 992858948494740178 ∧
  971681717457980054 ≤ 1000000000000000000*c ∧ 1000000000000000000*c ≤ 971681717457980055 ∧
  937196025272893057 ≤ 1000000000000000000*d ∧ 1000000000000000000*d ≤ 937196025272893058 ∧
  890581662373599951 ≤ 1000000000000000000*e ∧ 1000000000000000000*e ≤ 890581662373599952 ∧
  833422378472788132 ≤ 1000000000000000000*f ∧ 1000000000000000000*f ≤ 833422378472788133 ∧
  767641452030008888 ≤ 1000000000000000000*g ∧ 1000000000000000000*g ≤ 767641452030008889

/-- The first six forward-difference energies are below the squares of
the bounds used in the cross-history test, with an extra digit budget
for the fifth difference. -/
theorem energy_caps (b c d e f g : R) (h : Enclosed b c d e f g) :
    100000000000000*(2 - 2*b) < 1195078*1195078 ∧
    100000000000000*(6 - 8*b + 2*c) < 221777*221777 ∧
    100000000000000*(20 - 30*b + 12*c - 2*d) < 44838*44838 ∧
    100000000000000*(70 - 112*b + 56*c - 16*d + 2*e) < 9310*9310 ∧
    100000000000000*rough 1 b c d e f < 1952*1952 ∧
    100000000000000*(924 - 1584*b + 990*c - 440*d + 132*e - 24*f + 2*g) < 411*411 ∧
    380903 < 10000000000000*rough 1 b c d e f ∧
    10000000000000*rough 1 b c d e f < 380904 := by
  unfold Enclosed at h
  unfold rough
  grind

/-- A refined upper bound on the measured share of the total energy.
The hypotheses allow any orthogonal complement of nonnegative cost. -/
theorem energy_share (native extra cost p : R)
    (work : native ≤ 2097152*cost) (pos : 0 ≤ extra)
    (balance : cost + extra = 10*p) (cap : 10000000000000*p < 380904) :
    1000000*native < 53255*15 := by grind

/-- Slightly stronger speed exclusion using the fifth-order energy cap
rather than the loose bound 1/5000. -/
theorem speed_limit (q a b δ : R) (native : 15 ≤ 2097152*q)
    (triangle : q ≤ 10*(a+b)*(a+b)) (ha : 0 ≤ a) (ha' : 10000000*a ≤ 1952)
    (hb : 0 ≤ b) (hb' : b ≤ 30*δ) : 2168 < 100000000*δ := by
  by_cases large : 2168 < 100000000*δ
  · exact large
  have h : 10000000*(a+b) ≤ 8456 := by grind
  have t := OrderedRing.mul_nonneg (a := 8456-10000000*(a+b)) (b := 8456+10000000*(a+b))
    (by grind) (by grind)
  grind

end TriOctagon.SRGDMoving
