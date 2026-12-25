module

public import TriOctagon.ABCTailSweep

/-! The differentiation certificate is local in the input, including on
the boundary of a closed patch. Values and all five derivatives are
propagated together. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet Boxes FlipArithmetic

variable {z : V} {x y : Jet} {f g : V → ℝ}
theorem enc_div (a : Enc z x f) (b : Enc z y g) : Enc z (x/y) (fun i => f i/g i) := by
  simp only [div_eq_mul_inv]
  exact a.mul b.inv

theorem zero (z : V) : Enc z 0 (fun _ => 0) := constant (by simp [In,int])
theorem one (z : V) : Enc z 1 (fun _ => 1) := constant (by simp [In,int])

structure Twin (z : V) (a : DD Jet) (u : V → DD ℝ) : Prop where
  base : Enc z a.c (fun j => (u j).c)
  rest : Enc z a.d (fun j => (u j).d)

variable {a b : DD Jet} {u v : V → DD ℝ}
theorem Twin.full (h : Twin z a u) (t : Enc z x f) :
    Enc z (DD.full x a) (fun j => DD.full (f j) (u j)) :=
  h.base.add (t.mul h.rest)
theorem Twin.plus (h : Twin z a u) (k : Twin z b v) :
    Twin z (a.plus b) (fun j => (u j).plus (v j)) :=
  ⟨h.base.add k.base,h.rest.add k.rest⟩
theorem Twin.sub (h : Twin z a u) (k : Twin z b v) :
    Twin z (a.sub b) (fun j => (u j).sub (v j)) :=
  ⟨h.base.sub k.base,h.rest.sub k.rest⟩
theorem Twin.mul (h : Twin z a u) (t : Enc z x f) (k : Twin z b v) :
    Twin z (DD.mul x a b) (fun j => DD.mul (f j) (u j) (v j)) :=
  ⟨h.base.mul k.base,((h.rest.mul k.base).add (h.base.mul k.rest)).add
    ((t.mul h.rest).mul k.rest)⟩
theorem Twin.div (h : Twin z a u) (t : Enc z x f) (k : Twin z b v) :
    Twin z (DD.div x a b) (fun j => DD.div (f j) (u j) (v j)) :=
  ⟨enc_div h.base k.base,enc_div ((h.rest.mul k.base).sub (h.base.mul k.rest))
    (k.base.mul (k.full t))⟩
theorem Twin.root (h : Twin z a u) (t : Enc z x f) :
    Twin z (DD.root Jet.sqrt x a) (fun j => DD.root Real.sqrt (f j) (u j)) :=
  ⟨h.base.sqrt,enc_div h.rest (h.base.sqrt.add (h.full t).sqrt)⟩
theorem Twin.scale (h : Twin z a u) (w : Enc z x f) :
    Twin z (DD.scale x a) (fun j => DD.scale (f j) (u j)) :=
  ⟨w.mul h.base,w.mul h.rest⟩
theorem Twin.cube (h : Twin z a u) (t : Enc z x f) :
    Twin z (Eval.cube x a) (fun j => Eval.cube (f j) (u j)) :=
  (h.mul t h).mul t h
theorem Twin.trig (h : Twin z a u) (t : Enc z x f) (s : Bool) :
    Twin z (Eval.trig trig s x a) (fun j => Eval.trig tail s (f j) (u j)) :=
  let q := (h.full t).mul (h.full t)
  ⟨one z,q.mul (enc_trig s (t.mul q))⟩

theorem unitT (z : V) : Twin z (Eval.T Jet) (fun _ => Eval.T ℝ) := ⟨zero z,one z⟩
theorem dot {r s : Eval.Vec Jet} {R S : V → Eval.Vec ℝ}
    (h : ∀ i, Enc z (r i) (fun j => R j i)) (k : ∀ i, Enc z (s i) (fun j => S j i)) :
    Enc z (Eval.dot r s) (fun j => Eval.dot (R j) (S j)) :=
  (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))

def Constant (z : V) (a : Jet) (r : ℝ) := Enc z a (fun _ => r)

theorem input_sound {c : Strip.Cell} {r : ℝ} (h : Strip.In c (r*((2^192:ℤ):ℝ))) :
    Constant z (input c) r := by
  apply constant
  apply rounded (by decide +kernel : (0:ℤ)<2^192)
  all_goals
    rw [show r*S*↑((2:ℤ)^192) = r*↑((2:ℤ)^192)*S by ring]
    simp only [Int.cast_mul]
  · exact mul_le_mul_of_nonneg_right h.1 Boxes.positive.le
  · exact mul_le_mul_of_nonneg_right h.2 Boxes.positive.le

theorem par_sound {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) (z : V) :
    Params.Rel (Constant z) par (params u) := by
  have h := constants hu fx
  exact ⟨fun i => input_sound (h.u i),fun i j => input_sound (h.M i j),
    fun i j => input_sound (h.JR i j),fun b i => input_sound (h.V b i),
    fun i => input_sound (h.ve i),fun i => input_sound (h.vp i),
    fun b => input_sound (h.perp b),input_sound h.lc,input_sound h.ep⟩
end TriOctagon.ABC.Sweep
