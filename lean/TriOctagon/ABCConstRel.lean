module

public import TriOctagon.ABCInputs

/-! Pointwise comparison of the constant inputs of the divided quotient. -/
@[expose] public section
namespace TriOctagon.ABC

variable {α β γ δ : Type}

structure Params.Rel (R : α → β → Prop) (p : Params α) (q : Params β) : Prop where
  u : ∀ i, R (p.u i) (q.u i)
  M : ∀ i j, R (p.M i j) (q.M i j)
  JR : ∀ i j, R (p.JR i j) (q.JR i j)
  V : ∀ b i, R (p.V b i) (q.V b i)
  ve : ∀ i, R (p.ve i) (q.ve i)
  vp : ∀ i, R (p.vp i) (q.vp i)
  perp : ∀ b, R (p.perp b) (q.perp b)
  lc : R p.lc q.lc
  ep : R p.ep q.ep

theorem Params.Rel.map {R : α → β → Prop} {T : γ → δ → Prop}
    {p : Params α} {q : Params β} (h : Params.Rel R p q)
    (f : α → γ) (g : β → δ) (m : ∀ {a b}, R a b → T (f a) (g b)) :
    Params.Rel T (p.map f) (q.map g) :=
  ⟨fun i => m (h.u i), fun i j => m (h.M i j), fun i j => m (h.JR i j),
    fun b i => m (h.V b i), fun i => m (h.ve i), fun i => m (h.vp i),
    fun b => m (h.perp b), m h.lc, m h.ep⟩

end TriOctagon.ABC
