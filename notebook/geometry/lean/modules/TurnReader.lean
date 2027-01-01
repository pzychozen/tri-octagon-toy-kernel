import TurnBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! Reflections attain the lower bound. A lookup on the residues at
closure answers both questions. The period is a count of letter pairs. -/
namespace TriOctagon.TurnReader
open TwoFamilies TurnBound

def code (k : ℤ) : ℤ := if k%2 = 0 then k/2 else -(k/2)

theorem reflect (k : ℤ) (e : Bool) :
    code (hop k e) = (if e then 1 else 0) - code k := by
  cases e <;> simp [hop,code] <;> (repeat' split) <;> omega

theorem whole (n : ℤ) : code (12*n) = 6*n := by
  unfold code
  split <;> omega

variable {p B : ℕ}

def step (s : ZMod p) (e : Bool) := (if e then 1 else 0) - s

theorem track (w : List Bool) (k : ℤ) :
    w.foldl step (code k : ZMod p) = (code (walk w k) : ZMod p) := by
  induction w generalizing k with
  | nil => rfl
  | cons e w ih =>
    change w.foldl step (step (code k : ZMod p) e) = (code (walk w (hop k e)) : ZMod p)
    rw [← ih,reflect]
    cases e <;> simp [step]

theorem residue (p : ℕ) (w : List Bool) (n : ℤ) (cl : walk w 0 = 12*n) :
    w.foldl step (0:ZMod p) = ((6*n : ℤ) : ZMod p) := by
  have h := track (p:=p) w 0
  rw [cl,whole,show code 0 = 0 by decide,Int.cast_zero] at h
  exact h

theorem unique (hp : 2*B < p) (co : p.Coprime 6) {n m : ℤ}
    (hn : n.natAbs ≤ B) (hm : m.natAbs ≤ B)
    (eq : ((6*n : ℤ) : ZMod p) = ((6*m : ℤ) : ZMod p)) : n=m := by
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,← mul_sub,← Int.natAbs_dvd_natAbs,
    Int.natAbs_mul,Int.natAbs_natCast] at eq
  have h : p ∣ (m-n).natAbs := co.dvd_of_dvd_mul_left eq
  by_contra ne
  have pos : 0 < (m-n).natAbs := by omega
  have := Nat.le_of_dvd pos h
  omega

/-- There is at most one signed entry per residue in this finite table. -/
noncomputable def lookup (B : ℕ) (s : ZMod p) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, n.natAbs ≤ B ∧ ((6*n : ℤ) : ZMod p) = s then h.choose else 0

theorem signed (hp : 2*B < p) (co : p.Coprime 6) (w : List Bool) (n : ℤ)
    (cl : walk w 0 = 12*n) (small : n.natAbs ≤ B) :
    lookup B (w.foldl step (0:ZMod p)) = n := by
  rw [residue p w n cl]
  have h : ∃ m : ℤ, m.natAbs ≤ B ∧ ((6*m : ℤ) : ZMod p) = ((6*n : ℤ) : ZMod p) :=
    ⟨n,small,rfl⟩
  rw [lookup,dite_eq_left h]
  exact unique hp co h.choose_spec.1 small h.choose_spec.2

theorem sufficient (hp : 2*B < p) (co : p.Coprime 6) :
    Reads B (0:ZMod p) step (fun s => (lookup B s).natAbs) := by
  intro w n cl small
  exact congrArg Int.natAbs (signed hp co w n cl small)

theorem binary (w : List Bool) (n : ℤ) (cl : walk w 0 = 12*n) :
    (if (w.foldl step2 (false,false)).2 then 1 else 0 : ℕ) = n.natAbs % 2 := by
  rw [parity w n cl]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem attainable (B : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (s : S) (f : S → Bool → S) (o : S → ℕ),
      Fintype.card S = demand B ∧ Reads B s f o := by
  by_cases hb : 2 ≤ B
  · let inst : NeZero (demand B) := ⟨by have := demand_gt hb; omega⟩
    exact ⟨ZMod (demand B),inferInstance,0,step,_,ZMod.card _,sufficient (demand_gt hb)
      (demand_coprime hb)⟩
  rcases (show B=0 ∨ B=1 by omega) with rfl|rfl
  · refine ⟨Fin 1,inferInstance,0,fun s _ => s,fun _ => 0,by decide,?_⟩
    intro _ n _ h
    exact (Nat.eq_zero_of_le_zero h).symm
  · refine ⟨Bool × Bool,inferInstance,(false,false),step2,fun s => if s.2 then 1 else 0,
      by decide,?_⟩
    intro w n cl h
    exact (binary w n cl).trans (Nat.mod_eq_of_lt (by omega))

theorem exact_minimum (B : ℕ) :
    IsLeast {n : ℕ | ∃ (S : Type) (_ : Fintype S) (s : S) (f : S → Bool → S) (o : S → ℕ),
      Fintype.card S = n ∧ Reads B s f o} (demand B) := by
  refine ⟨attainable B,?_⟩
  rintro _ ⟨S,inst,s,f,o,rfl,h⟩
  exact lower h

end TriOctagon.TurnReader
