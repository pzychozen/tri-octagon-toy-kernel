module

public import TriOctagon.StripCase
public import TriOctagon.Flip

/-! Real scalar expressions and validated interval evaluation for M2.
Rational constants do one outward division, independently of their denominator. -/
@[expose] public section
namespace TriOctagon.FlipArithmetic
open Boxes ZInterval
abbrev Site := ZMod 3
abbrev U := BranchChart.U

inductive E where
  | coord (i : Site)
  | rat (n d : ℤ)
  | add (x y : E)
  | sub (x y : E)
  | mul (x y : E)
  | inv (x : E)
  | sqrt (x : E)

instance : Add E := ⟨E.add⟩
instance : Sub E := ⟨E.sub⟩
instance : Mul E := ⟨E.mul⟩
instance : Div E := ⟨fun a b => a * b.inv⟩
instance : Neg E := ⟨fun a => E.rat 0 1 - a⟩
instance (n : ℕ) : OfNat E n := ⟨E.rat n 1⟩

def Host (u : U) := ∀ i, Strip.In (StripCase.hostM2 i) (u i * Strip.T)
def coordBox (i : Site) : Box :=
  if i = 0 then ⟨1554467816928818003448592547456,1554467816928818003448592547457⟩
  else if i = 1 then ⟨1573421131869043114555479915877,1573421131869043114555479915878⟩
  else ⟨2085939972794636476507159514291,2085939972794636476507159514292⟩

structure Out where
  v : Box
  ok : Bool

def eval : E → Out
  | .coord i => ⟨coordBox i,true⟩
  | .rat n d => ⟨over (int n) d,decide (0 < d)⟩
  | .add x y => ⟨plus (eval x).v (eval y).v,(eval x).ok && (eval y).ok⟩
  | .sub x y => ⟨minus (eval x).v (eval y).v,(eval x).ok && (eval y).ok⟩
  | .mul x y => ⟨times (eval x).v (eval y).v,(eval x).ok && (eval y).ok⟩
  | .inv x => ⟨invert (eval x).v,(eval x).ok && decide (0 < (eval x).v.lo)⟩
  | .sqrt x => ⟨root (eval x).v,(eval x).ok && decide (0 < (eval x).v.lo)⟩

noncomputable def val (u : U) : E → ℝ
  | .coord i => u i
  | .rat n d => (n:ℝ)/d
  | .add x y => val u x + val u y
  | .sub x y => val u x - val u y
  | .mul x y => val u x * val u y
  | .inv x => (val u x)⁻¹
  | .sqrt x => Real.sqrt (val u x)

theorem sound {u : U} (h : Host u) (e : E) :
    (eval e).ok = true → In (eval e).v (val u e) := by
  induction e with
  | coord i =>
    intro _
    exact StripCase.convertBox (h i)
      ((by decide +kernel : ∀ j : Site,
        (coordBox j).lo * Strip.T ≤ (StripCase.hostM2 j).1 * S ∧
        (StripCase.hostM2 j).2 * S ≤ (coordBox j).hi * Strip.T) i)
  | rat n d =>
    simp only [eval,val,decide_eq_true_eq]
    exact fun hd => (exactInt n).div hd
  | add x y hx hy =>
    simp only [eval,val,Bool.and_eq_true]
    exact fun h => (hx h.1).add (hy h.2)
  | sub x y hx hy =>
    simp only [eval,val,Bool.and_eq_true]
    exact fun h => (hx h.1).sub (hy h.2)
  | mul x y hx hy =>
    simp only [eval,val,Bool.and_eq_true]
    exact fun h => (hx h.1).mul (hy h.2)
  | inv x hx =>
    simp only [eval,val,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => reciprocal (hx h.1) h.2
  | sqrt x hx =>
    simp only [eval,val,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => radical (hx h.1) h.2.le

def cert (x : E) (l r : ℤ) :=
  (eval x).ok = true ∧ l * 10^17 < (eval x).v.lo ∧ (eval x).v.hi < r * 10^17
instance (x : E) (l r : ℤ) : Decidable (cert x l r) := by unfold cert; infer_instance

theorem bound {u : U} (h : Host u) {e : E} {l r : ℤ} (hc : cert e l r) :
    (l:ℝ)/10^13 < val u e ∧ val u e < (r:ℝ)/10^13 := by
  obtain ⟨lo,hi⟩ := sound h e hc.1
  have h₁ : (l:ℝ)*10^17 < (eval e).v.lo := by exact_mod_cast hc.2.1
  have h₂ : ((eval e).v.hi:ℝ) < r*10^17 := by exact_mod_cast hc.2.2
  unfold S at lo hi
  push_cast at lo hi
  constructor <;> linarith only [lo,hi,h₁,h₂]

@[simp] theorem val_add (u : U) (a b : E) : val u (a+b) = val u a + val u b := rfl
@[simp] theorem val_sub (u : U) (a b : E) : val u (a-b) = val u a - val u b := rfl
@[simp] theorem val_mul (u : U) (a b : E) : val u (a*b) = val u a * val u b := rfl
@[simp] theorem val_div (u : U) (a b : E) : val u (a/b) = val u a / val u b :=
  (div_eq_mul_inv _ _).symm
theorem val_nat (u : U) (n : ℕ) : val u (OfNat.ofNat n : E) = n := by
  change (↑(n:ℤ) : ℝ) / (↑(1:ℤ):ℝ) = _
  simp
@[simp] theorem val_zero (u : U) : val u 0 = 0 := by simpa using val_nat u 0
@[simp] theorem val_one (u : U) : val u 1 = 1 := by simpa using val_nat u 1
@[simp] theorem val_neg (u : U) (a : E) : val u (-a) = -val u a := by
  change val u (0-a) = _
  simp
@[simp] theorem val_coord (u : U) (i : Site) : val u (.coord i) = u i := rfl

end TriOctagon.FlipArithmetic
