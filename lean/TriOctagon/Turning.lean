module

public import TriOctagon.Enclose

/-! Exact terminal checks for the original signed-turn seed. The bounds
are endpoints in units of 10⁻¹⁰. No floating input or execution oracle. -/
@[expose] public section
namespace TriOctagon.Turning
open Enclose Native Boxes Bearings

noncomputable def initial : State 3 := fun i => ⟨1,if i = 2 then -2 else 1⟩
def seed : Row := fun i => (int 1, if i = 2 then int (-2) else int 1)

abbrev V := Cell × Cell × Cell
def unpack (x : V) : Row := fun i => if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2
def pack (x : Row) : V := (x 0,x 1,x 2)
def line : ℕ → V
  | 0 => pack seed
  | n+1 => pack (advance (unpack (line n)))

def accept (x : Row) := decide (7569*S < 10000*(size (stage x 0)).lo ∧
  7569*S < 10000*(size (stage x 1)).lo ∧ 7569*S < 10000*(size (stage x 2)).lo)
def verify : ℕ → Bool
  | 0 => true
  | n+1 => verify n && accept (unpack (line n))

theorem three (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem unpack_pack (x : Row) : unpack (pack x) = x := by
  funext i
  rcases three i with rfl|rfl|rfl <;> rfl

theorem margin {x : Row} (h : accept x) :
    ∀ i, 7569*S < 10000*(size (stage x i)).lo := by
  have he := of_decide_eq_true h
  intro i
  rcases three i with rfl|rfl|rfl
  · exact he.1
  · exact he.2.1
  · exact he.2.2

theorem accepted {x : Row} (h : accept x) : ok x := by
  intro i
  linarith [margin h i,Boxes.pos]

theorem base : Covers seed initial := by
  intro i
  simp only [Holds,seed,initial]
  split
  · exact ⟨by simpa using exactInt 1, by simpa using exactInt (-2)⟩
  · exact ⟨by simpa using exactInt 1, by simpa using exactInt 1⟩

theorem enclose {n : ℕ} (hv : verify n) :
    Covers (unpack (line n)) (phaseStep^[n] initial) := by
  induction n with
  | zero => rw [line,unpack_pack]; exact base
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at hv
    rw [line,unpack_pack,Function.iterate_succ_apply']
    exact (ih hv.1).advance (accepted hv.2)

theorem lower_bound {n : ℕ} (hv : verify n) (j : ℕ) (hj : j < n) (i : ZMod 3) :
    87/100 < ‖pre (1/10) (1/60) phaseWells (phaseStep^[j] initial) i‖ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at hv
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · have hh : 7569*(S:ℝ) < 10000*(size (stage (unpack (line j)) i)).lo := by
        exact_mod_cast margin hv.2 i
      have hb := ((enclose hv.1).stage i).size_bound.1
      have he : (87/100:ℝ)^2 < ‖pre (1/10) (1/60) phaseWells (phaseStep^[j] initial) i‖^2 := by
        apply (mul_lt_mul_iff_left₀ positive).mp
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) he
    · exact ih hv.1 hl

theorem regular {n : ℕ} (hv : verify n) (j : ℕ) (hj : j < n) (i : ZMod 3) :
    pre (1/10) (1/60) phaseWells (phaseStep^[j] initial) i ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 87/100).trans (lower_bound hv j hj i))

def meanBox (x : Row) : Cell :=
  let s := sum (sum (x 0) (x 1)) (x 2)
  (over s.1 3,over s.2 3)

theorem average {x : Row} {q : State 3} (h : Covers x q) :
    Holds (meanBox x) (Graph.mean q) := by
  have he := ((h 0).add (h 1)).add (h 2)
  change Holds (sum (sum (x 0) (x 1)) (x 2)) (Graph.total q) at he
  unfold Holds meanBox Graph.mean
  constructor
  · simpa [Complex.div_re,Complex.normSq_apply] using he.1.div (show (0:ℤ) < 3 by decide)
  · simpa [Complex.div_im,Complex.normSq_apply] using he.2.div (show (0:ℤ) < 3 by decide)

def delta (n : ℕ) := diff (meanBox (unpack (line (n+1)))) (meanBox (unpack (line n)))
noncomputable def increment (n : ℕ) :=
  Graph.mean (phaseStep^[n+1] initial) - Graph.mean (phaseStep^[n] initial)

theorem inc {n : ℕ} (hv : verify (n+1)) : Holds (delta n) (increment n) :=
  (average (enclose hv)).sub (average (enclose (Bool.and_eq_true_iff.mp hv).1))

def contains (x : Box) (l u : ℤ) : Bool :=
  decide (l*S ≤ x.lo*10^10 ∧ x.hi*10^10 ≤ u*S)

theorem interval {x : Box} {l u : ℤ} {z : ℝ} (h : In x z) (hc : contains x l u) :
    l/10^10 ≤ z ∧ z ≤ u/10^10 := by
  have hb := of_decide_eq_true hc
  have h₁ : (l:ℝ)*S ≤ x.lo*10^10 := by exact_mod_cast hb.1
  have h₂ : (x.hi:ℝ)*10^10 ≤ u*S := by exact_mod_cast hb.2
  constructor
  · apply (mul_le_mul_iff_left₀ positive).mp
    linarith [h.1]
  · apply (mul_le_mul_iff_left₀ positive).mp
    linarith [h.2]

def test :=
  verify 2 && contains (delta 0).1 (-2031076834) (-2031076833) &&
    contains (delta 0).2 2003797848 2003797849 &&
    contains (delta 1).1 (-463219019) (-463219018) &&
    contains (delta 1).2 (-88332477) (-88332476) &&
    contains (wedge (delta 0) (delta 1)) 110760731 110760732

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem checked : test = true := by decide +kernel

theorem bounds :
    (-0.2031076834 ≤ (increment 0).re ∧ (increment 0).re ≤ -0.2031076833) ∧
    (0.2003797848 ≤ (increment 0).im ∧ (increment 0).im ≤ 0.2003797849) ∧
    (-0.0463219019 ≤ (increment 1).re ∧ (increment 1).re ≤ -0.0463219018) ∧
    (-0.0088332477 ≤ (increment 1).im ∧ (increment 1).im ≤ -0.0088332476) ∧
    (0.0110760731 ≤ (star (increment 0) * increment 1).im ∧
     (star (increment 0) * increment 1).im ≤ 0.0110760732) := by
  have h := checked
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv,ha⟩,hb⟩,hc⟩,hd⟩,he⟩ := h
  have x := inc (n := 0) (Bool.and_eq_true_iff.mp hv).1
  have y := inc (n := 1) hv
  have ht : In (wedge (delta 0) (delta 1)) (star (increment 0) * increment 1).im := by
    rw [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg]
    exact (x.1.mul y.2).sub (x.2.mul y.1)
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert interval x.1 ha using 2 <;> norm_num
  · convert interval x.2 hb using 2 <;> norm_num
  · convert interval y.1 hc using 2 <;> norm_num
  · convert interval y.2 hd using 2 <;> norm_num
  · convert interval ht he using 2 <;> norm_num

theorem ratio :
    ‖initial 0‖^2 / ‖initial 2‖^2 = 2/5 ∧
    ‖phaseStep initial 0‖^2 / ‖phaseStep initial 2‖^2 = 153215002/157056005 ∧
    (153215002/157056005:ℝ) ≠ 2/5 := by
  simp only [phaseStep,step,sync,pre,lap,initial,phaseWells,Native.turn_norm,
    show (0:ZMod 3)-1 = 2 by decide,show (2:ZMod 3)+1 = 0 by decide]
  norm_num [← Complex.ofReal_pow,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    show (0:ZMod 3) ≠ 2 by decide,show (2:ZMod 3) ≠ 0 by decide,
    show (2:ZMod 3) ≠ 1 by decide,show (1:ZMod 3) ≠ 2 by decide]

end TriOctagon.Turning
