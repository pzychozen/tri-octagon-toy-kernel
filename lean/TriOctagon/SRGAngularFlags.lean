module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum

/-!
# Flag registration on the 24 angular slots

Each slot is 15 degrees. A flag is a labelled panel j and local mark k.
The formulas specify the angular and Gray conventions explicitly.
The final arithmetic is conditional on the supplied multiplicities and sign.
-/
@[expose] public section
namespace TriOctagon.SRGAngularFlags

abbrev Flag := Fin 3 × Fin 8

def slot (p : Flag) : Fin 24 :=
  ⟨(8*p.1.val + 3*p.2.val) % 24, Nat.mod_lt _ (by decide)⟩

def decode (s : Fin 24) : Flag :=
  (⟨(2*s.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3*s.val) % 8, Nat.mod_lt _ (by decide)⟩)

theorem decode_slot : ∀ p : Flag, decode (slot p) = p := by
  rw [Prod.forall]
  decide
theorem slot_decode : ∀ s : Fin 24, slot (decode s) = s := by decide

theorem slot_bijective : Function.Bijective slot :=
  ⟨Function.LeftInverse.injective decode_slot,Function.RightInverse.surjective slot_decode⟩

def gray (k : Fin 8) : ℕ := k.val ^^^ (k.val / 2)

def vertex (s : Fin 24) : ℕ := gray (decode s).2

def bitSum (v : ℕ) : ℕ := v%2 + v/2%2 + v/4%2

/-- Least significant bit is the bit for vertex zero. -/
def bit105 (v : ℕ) : ℕ := 105 / (2^v) % 2

theorem gray_range : ∀ k : Fin 8, gray k < 8 := by decide

theorem support_105 : ∀ v : Fin 8, bit105 v = 1 ↔
    v.val = 0 ∨ v.val = 3 ∨ v.val = 5 ∨ v.val = 6 := by decide

theorem cube_parity : ∀ v : Fin 8, bit105 v = 1 ↔ bitSum v % 2 = 0 := by decide

theorem flag_parity : ∀ p : Flag,
    (slot p).val % 2 = p.2.val % 2 ∧ (slot p).val % 2 = bitSum (gray p.2) % 2 := by
  rw [Prod.forall]
  decide

theorem angular_parity : ∀ s : Fin 24,
    (s.val % 2 = 0 ↔ bit105 (vertex s) = 1) ∧ s.val % 2 = bitSum (vertex s) % 2 := by decide

/-- Two disjoint lists give a constructive splitting into two dozens. -/
def half (b : Fin 2) (j : Fin 12) : Fin 24 := ⟨2*j.val+b.val,by omega⟩

def unpack (s : Fin 24) : Fin 2 × Fin 12 :=
  (⟨s.val%2, by omega⟩, ⟨s.val/2,by omega⟩)

theorem two_dozens : (∀ s : Fin 24, half (unpack s).1 (unpack s).2 = s) ∧
    (∀ b : Fin 2, ∀ j : Fin 12, unpack (half b j) = (b,j)) := by decide

theorem dozen_support : ∀ j : Fin 12,
    bit105 (vertex (half 0 j)) = 1 ∧ bit105 (vertex (half 1 j)) = 0 := by decide

/-- n applications of a positive two-slot (30 degree) step. -/
def shift (s : Fin 24) (n : ℕ) : Fin 24 :=
  ⟨(s.val + 2*n) % 24, Nat.mod_lt _ (by decide)⟩

def advance (p : Flag) : Flag :=
  (⟨(p.1.val+1)%3,by omega⟩, ⟨(p.2.val+6)%8,by omega⟩)

theorem step_two : ∀ p : Flag, decode (shift (slot p) 1) = advance p := by
  rw [Prod.forall]
  decide

theorem step_four : ∀ p : Flag,
    (decode (shift (slot p) 2)).1.val = (p.1.val+2)%3 ∧
    (decode (shift (slot p) 2)).2.val = (p.2.val+4)%8 := by
  rw [Prod.forall]
  decide

def vertexMap (v : ℕ) : ℕ := [5,4,1,0,7,6,3,2][v]?.getD 8

theorem gray_transport : ∀ s : Fin 24, vertex (shift s 1) = vertexMap (vertex s) := by decide

theorem step_iteration (s : Fin 24) (n : ℕ) :
    shift (shift s n) 1 = shift s (n+1) := by
  apply Fin.ext
  simp only [shift]
  omega

theorem exact_period (s : Fin 24) (n : ℕ) : shift s n = s ↔ 12 ∣ n := by
  rw [Fin.ext_iff]
  simp only [shift]
  omega

theorem vertex_period : ∀ s : Fin 24,
    vertex (shift s 4) = vertex s ∧ vertex (shift s 1) ≠ vertex s ∧
    vertex (shift s 2) ≠ vertex s ∧ vertex (shift s 3) ≠ vertex s := by decide

/-- Uniform signed weight for each angular slot, given the stated counts. -/
def signedWeight (_ : Fin 24) : ℚ := (2*128*(-3) : ℚ)/(3*256)

theorem signed_at_each_slot (s : Fin 24) : signedWeight s = -1 := by norm_num [signedWeight]

/-- The registered flag label combines a panel number with its Gray vertex. -/
def label (s : Fin 24) : Fin 24 :=
  ⟨8*(decode s).1.val + vertex s, by
    unfold vertex
    have := gray_range (decode s).2
    omega⟩

def unlabel (v : Fin 24) : Fin 24 :=
  let x := v.val%8
  slot (⟨v.val/8,by omega⟩,⟨(x ^^^ (x/2) ^^^ (x/4))%8,by omega⟩)

theorem label_bijective : Function.Bijective label := by
  have h : ∀ s, unlabel (label s) = s := by decide
  have g : ∀ v, label (unlabel v) = v := by decide
  exact ⟨Function.LeftInverse.injective h,Function.RightInverse.surjective g⟩

theorem registered_masks : ∀ s : Fin 24,
    (105*0x010101 / (2^(label s).val))%2 = 1 - s.val%2 ∧
    (150*0x010101 / (2^(label s).val))%2 = s.val%2 := by decide

theorem half_weight (b : Fin 2) : (∑ j : Fin 12, signedWeight (half b j)) = -12 := by
  simp [signed_at_each_slot]

theorem total_weight : (∑ s : Fin 24, signedWeight s) = -24 := by
  simp [signed_at_each_slot]

end TriOctagon.SRGAngularFlags
