import Std

/- This algebraic reduction takes the intermediate-value property of each
   linear projection as a hypothesis. It contains no trajectory data. -/
namespace ObserverExchange
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def hitsZero (f : R → R) : Prop :=
  0 < f 0 → f 1 < 0 → ∃ t, 0 < t ∧ t < 1 ∧ f t = 0

theorem any_line (x y : R → R)
    (h0 : x 0 = 1) (h1 : x 1 = -1) (k0 : y 0 = 0) (k1 : y 1 = 0)
    (iv : ∀ m : R, hitsZero (fun t => x t - m*y t)) (m : R) :
    ∃ t, 0 < t ∧ t < 1 ∧ x t = m*y t := by
  have a : 0 < x 0 - m*y 0 := by rw [h0,k0]; grind
  have b : x 1 - m*y 1 < 0 := by rw [h1,k1]; grind
  obtain ⟨t,ht,lt,e⟩ := iv m a b
  exact ⟨t,ht,lt,by grind⟩

theorem three_interior_lines (x y : R → R)
    (h0 : x 0 = 1) (h1 : x 1 = -1) (k0 : y 0 = 0) (k1 : y 1 = 0)
    (unit : ∀ t, x t * x t + y t * y t = 1)
    (iv : ∀ m : R, hitsZero (fun t => x t - m*y t)) :
    ∃ a b c : R, (0 < a ∧ a < 1) ∧ (0 < b ∧ b < 1) ∧ (0 < c ∧ c < 1) ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ x a = y a ∧ x b = 0 ∧ x c = -y c ∧
      2 * (x a * x a) = 1 ∧ 2 * (x c * x c) = 1 := by
  have hit := any_line x y h0 h1 k0 k1 iv
  obtain ⟨a,a0,a1,ha⟩ := hit 1
  obtain ⟨b,b0,b1,hb⟩ := hit 0
  obtain ⟨c,c0,c1,hc⟩ := hit (-1)
  have ua := unit a
  have uc := unit c
  have ea : x a = y a := by grind
  have eb : x b = 0 := by grind
  have ec : x c = -y c := by grind
  have ab : a ≠ b := by intro e; subst b; grind
  have bc : b ≠ c := by intro e; subst b; grind
  have ac : a ≠ c := by
    intro e
    subst c
    have h : y a = 0 := by grind
    grind
  exact ⟨a,b,c,⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩,ab,bc,ac,ea,eb,ec,by grind,by grind⟩

#print axioms three_interior_lines
end ObserverExchange
