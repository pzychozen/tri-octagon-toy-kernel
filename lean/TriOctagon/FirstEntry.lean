module

public import TriOctagon.CloseBox
public import TriOctagon.ConeEntry
public import TriOctagon.TurnTail

/-! The Lab's separate, stronger first-entry observation. One universal
interval chain covers the entire six-real-coordinate input box. -/
@[expose] public section
namespace TriOctagon.FirstEntry
open Enclose Native Boxes Bearings Turning CloseBox

def dotBox (a b : Cell) := plus (times a.1 b.1) (times a.2 b.2)
def outside (x : V) := decide (1000*(wedge x.2.1 x.2.2).hi < -268*(dotBox x.2.1 x.2.2).hi)
def ann (a : Cell) := decide (81*S < 100*(size a).lo ∧ 100*(size a).hi < 121*S ∧ 0 < a.1.lo)
def testPair (a b : Cell) := decide (10000*max (wedge a b).hi (-(wedge a b).lo) < 2679*(dotBox a b).lo)
def inside (x : V) := ann x.1 && ann x.2.1 && ann x.2.2 && testPair x.1 x.2.1 && testPair x.1 x.2.2 && testPair x.2.1 x.2.2
def chain : ℕ → Bool
  | 0 => true
  | n+1 => chain n && allowed (unpack (course n)) && outside (course n)

def shift (n : ℕ) := diff (meanBox (unpack (course (n+1)))) (meanBox (unpack (course n)))
def turnCheck := contains (wedge (shift 0) (shift 1)) 110760700 110760800

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem checked : (chain 41 && inside (course 41) && turnCheck) = true := by decide +kernel

variable {a b : Cell} {z w : ℂ} {q : State 3}

theorem product (ha : Holds a z) (hb : Holds b w) :
    In (dotBox a b) (ConeEntry.dot z w) ∧ In (wedge a b) (ConeEntry.det z w) :=
  ⟨(ha.1.mul hb.1).add (ha.2.mul hb.2),(ha.1.mul hb.2).sub (ha.2.mul hb.1)⟩

theorem reject {x : V} (h : Covers (unpack x) q) (he : outside x) : ¬ Admitted q := by
  have h₁ : Holds x.2.1 (q 1) := h 1
  have h₂ : Holds x.2.2 (q 2) := h 2
  obtain ⟨hp,hd⟩ := product h₁ h₂
  have hh : 1000*((wedge x.2.1 x.2.2).hi:ℝ) < -268*(dotBox x.2.1 x.2.2).hi := by
    exact_mod_cast of_decide_eq_true he
  apply ConeExclusion.outside
  apply (mul_lt_mul_iff_left₀ positive).mp
  unfold ConeEntry.dot at hp
  unfold ConeEntry.det at hd
  linarith only [hh,hp.2,hd.2]

theorem range (ha : Holds a z) (h : ann a) :
    (9/10:ℝ)^2 < ‖z‖^2 ∧ ‖z‖^2 < (11/10:ℝ)^2 ∧ 0 < z.re := by
  obtain ⟨hl,hh,hp⟩ := of_decide_eq_true h
  have hlo : 81*(S:ℝ) < 100*(size a).lo := by exact_mod_cast hl
  have hhi : 100*((size a).hi:ℝ) < 121*S := by exact_mod_cast hh
  have hpos : (0:ℝ) < a.1.lo := by exact_mod_cast hp
  refine ⟨?_,?_,?_⟩ <;> apply (mul_lt_mul_iff_left₀ positive).mp
  · linarith [ha.size_bound.1]
  · linarith [ha.size_bound.2]
  · linarith [ha.1.1]

def Close (z w : ℂ) := 10000*|ConeEntry.det z w| < 2679*ConeEntry.dot z w

theorem close (ha : Holds a z) (hb : Holds b w) (hh : testPair a b) : Close z w := by
  obtain ⟨hp,hd⟩ := product ha hb
  have ht : 10000*max ((wedge a b).hi:ℝ) (-((wedge a b).lo:ℝ)) < 2679*(dotBox a b).lo := by
    exact_mod_cast of_decide_eq_true hh
  unfold Close
  apply (mul_lt_mul_iff_left₀ positive).mp
  rcases le_total 0 (ConeEntry.det z w) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hp.1,hd.2,ht,le_max_left ((wedge a b).hi:ℝ) (-((wedge a b).lo:ℝ))]
  · rw [abs_of_nonpos h]
    linarith only [hp.1,hd.1,ht,le_max_right ((wedge a b).hi:ℝ) (-((wedge a b).lo:ℝ))]

theorem reverse (h : Close z w) : Close w z := by
  have he : ConeEntry.det w z = -ConeEntry.det z w := by unfold ConeEntry.det; ring
  have hd : ConeEntry.dot w z = ConeEntry.dot z w := by unfold ConeEntry.dot; ring
  rw [Close,he,hd,abs_neg]
  exact h

theorem enter {x : V} (h : Covers (unpack x) q) (he : inside x) : Admitted q := by
  have h₀ : Holds x.1 (q 0) := h 0
  have h₁ : Holds x.2.1 (q 1) := h 1
  have h₂ : Holds x.2.2 (q 2) := h 2
  simp only [inside,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hab⟩,hac⟩,hbc⟩ := he
  apply ConeEntry.inside
  · intro i
    rcases three i with rfl|rfl|rfl
    · exact range h₀ ha
    · exact range h₁ hb
    · exact range h₂ hc
  intro i j hij
  have h01 := close h₀ h₁ hab
  have h02 := close h₀ h₂ hac
  have h12 := close h₁ h₂ hbc
  change Close (q i) (q j)
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | assumption | apply reverse; assumption

theorem through {n : ℕ} (hx : near q) (hc : chain n) :
    Covers (unpack (course n)) (phaseStep^[n] q) ∧
    ∀ j : ℕ, j < n → ¬ Admitted (phaseStep^[j] q) := by
  induction n with
  | zero =>
    rw [course,unpack_pack]
    exact ⟨CloseBox.base hx,by intro j hj; omega⟩
  | succ n ih =>
    rw [chain,Bool.and_eq_true,Bool.and_eq_true] at hc
    obtain ⟨hb,he⟩ := ih hc.1.1
    rw [course,unpack_pack,Function.iterate_succ_apply']
    refine ⟨CloseBox.step hb hc.1.2,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · exact reject hb hc.2
    · exact he j hl

theorem first (hx : near q) (n : ℕ) : Admitted (phaseStep^[n] q) ↔ 41 ≤ n := by
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨hv,hr⟩ := through hx hc
  refine ⟨fun h => le_of_not_gt (fun hn => hr n hn h),fun hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact NPC.stays (enter hv he) k

theorem early_turn (hx : near q) :
    0.01107607 ≤ TurnOpen.turn q ∧ TurnOpen.turn q ≤ 0.01107608 := by
  have h := (Bool.and_eq_true_iff.mp checked).2
  have c₁ := (through (n := 1) hx (by decide +kernel)).1
  have c₂ := (through (n := 2) hx (by decide +kernel)).1
  have c₀ := (through (n := 0) hx (by decide +kernel)).1
  have f : Holds (shift 0) (Graph.mean (phaseStep q) - Graph.mean q) :=
    (average c₁).sub (average c₀)
  have g : Holds (shift 1) (Graph.mean (phaseStep (phaseStep q)) - Graph.mean (phaseStep q)) :=
    (average c₂).sub (average c₁)
  have ht : In (wedge (shift 0) (shift 1)) (TurnOpen.turn q) := by
    rw [TurnOpen.turn,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      neg_mul,← sub_eq_add_neg]
    exact (f.1.mul g.2).sub (f.2.mul g.1)
  unfold turnCheck at h
  convert interval ht h using 2 <;> norm_num

end TriOctagon.FirstEntry
