module

public import TriOctagon.Boundary

/-!
NGI 21. Conditional spring readout and integer slot timing.
The adopted mask, a shared tick rate and the counter modulus are inputs.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.SpringClock

/-- The 042 spring-only update at receiver displacement x. -/
def velocity (v x z gain : ℝ) :=
  0.8*v + 0.05*z - 0.30*x - 0.10*x*gain

def residual (v x z nextV : ℝ) :=
  nextV - 0.8*v - 0.05*z + 0.30*x

theorem residual_exact (v x z gain : ℝ) :
    residual v x z (velocity v x z gain) = -0.10*x*gain := by
  unfold residual velocity
  ring

theorem invisible_iff (v x z gain : ℝ) :
    residual v x z (velocity v x z gain) = 0 ↔ x = 0 ∨ gain = 0 := by
  rw [residual_exact]
  norm_num [mul_eq_zero]

/-- Deterministic bound on the error of the residual for known local z. -/
theorem residual_error (v x z n a b c e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) :
    |residual (v+a) (x+b) z (n+c) - residual v x z n| ≤ 2.1*e := by
  rw [abs_le] at *
  unfold residual
  constructor <;> linarith

theorem detectable (r m e threshold : ℝ) (h : |m-r| ≤ e)
    (margin : threshold + e < |r|) : threshold < |m| := by
  rw [abs_le] at h
  by_contra! bad
  rw [abs_le] at bad
  apply (not_le_of_gt margin)
  rw [abs_le]
  constructor <;> linarith

/-- Ideal measured pulse, inclusive first sample and exclusive falling edge. -/
def first (j : Fin 15) : ℕ := 17 - j.val
def fall (j : Fin 15) : ℕ := 19 + j.val
def width (j : Fin 15) : ℕ := fall j - first j

theorem fits_sweep (j : Fin 15) :
    0 < first j ∧ first j < fall j ∧ fall j < 35 := by
  unfold first fall
  omega

theorem count_samples (j : Fin 15) : width j = 2*(j.val + 1) := by
  unfold width fall first
  omega

theorem decode (j : Fin 15) :
    width j / 2 - 1 = j.val ∧ 18 + width j / 2 = fall j := by
  rw [count_samples]
  unfold fall
  omega

/-- A reads j at sweep start. B reads j + offset then, modulo 15.
    The reader sees only its own label at the falling edge and the count. -/
def readOffset (slot : ℤ) (n : ℕ) : ℤ :=
  (slot - (18 + ((n/2 : ℕ) : ℤ)) - ((n/2 - 1 : ℕ) : ℤ)) % 15

theorem one_way (j : Fin 15) (offset d : ℤ) :
    readOffset ((j.val + offset + d + fall j) % 15) (width j) =
      (offset+d) % 15 := by
  unfold readOffset
  rw [count_samples]
  unfold fall
  omega

theorem known_delay (j : Fin 15) (offset d : ℤ) :
    (readOffset ((j.val + offset + d + fall j) % 15) (width j) - d) % 15 =
      offset % 15 := by
  rw [one_way]
  omega

theorem delay_ambiguity (j : Fin 15) (offset d : ℤ) :
    readOffset ((j.val + offset + (d+1) + fall j) % 15) (width j) =
    readOffset ((j.val + (offset+1) + d + fall j) % 15) (width j) ∧
    offset % 15 ≠ (offset+1) % 15 := by
  rw [one_way, one_way]
  omega

/-- Return label minus its local estimate, plus half the round trip.
    The reply starts immediately after the received 35-sample sweep. -/
theorem equal_delays (sender offset d : ℤ) :
    (sender - ((sender-offset+d) % 15) + ((35+d+d)-35)/2) % 15 =
      offset % 15 := by omega

/-- At odd round trips the split rule can abstain. Even round trips
    also fail for unequal bounded legs. -/
theorem split_correct_iff (sender offset f r : ℤ)
    (hf : 0 ≤ f ∧ f ≤ 14) (hr : 0 ≤ r ∧ r ≤ 14) (even : (f+r)%2 = 0) :
    (sender - ((sender-offset+r) % 15) + (f+r)/2) % 15 =
      offset % 15 ↔ f = r := by omega

def allowed (m r : ℤ) := 0 ≤ r ∧ r ≤ 14 ∧ 0 ≤ m-r ∧ m-r ≤ 14

theorem unique_split_iff (m : ℤ) :
    (∃! r, allowed m r) ↔ m = 0 ∨ m = 28 := by
  unfold allowed
  constructor
  · rintro ⟨r, h, only⟩
    by_contra! bad
    by_cases a : r < 14 ∧ 0 < m-r
    · have := only (r+1) (by omega)
      omega
    · have := only (r-1) (by omega)
      omega
  · rintro (rfl|rfl)
    · exact ⟨0, by omega, by intro r h; omega⟩
    · exact ⟨14, by omega, by intro r h; omega⟩

/-- A lower opening (even tick) and a zero slot coincide every 30 ticks. -/
theorem marker_period (a b origin : ℤ)
    (ha : a%2=0 ∧ (a+origin)%15=0) (hb : b%2=0 ∧ (b+origin)%15=0) :
    (b-a)%30=0 := by omega

theorem marker_wait (request origin : ℤ) :
    ∃ t, request ≤ t ∧ t < request+30 ∧ t%2=0 ∧ (t+origin)%15=0 := by
  refine ⟨request + ((14 * origin - request) % 30), ?_⟩
  omega

end TriOctagon.SpringClock
