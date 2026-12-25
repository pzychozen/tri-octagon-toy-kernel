module

public import TriOctagon.OuterSigns

/-! Transfer from finite support certificates to all maximal normalized
faces, with exact vertex and facet counts. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterInventory
open Shell RidgeClosure FacetStars OuterSigns

def valid (n : ℕ) (M : Census) :=
  decide M.Nodup &&
  (M.all fun f => decide f.Nodup && (f.all fun i => decide (i < n)) &&
    decide (f.length = 3 ∨ f.length = 4 ∨ f.length = 6)) &&
  (M.all fun f => M.all fun g => f == g || f.any (fun i => !(g.contains i))) &&
  ((List.range n).all fun i => (List.range n).all fun j =>
    i == j || M.any fun f => f.contains i && !(f.contains j))

structure DataOK (n : ℕ) (M : Census) : Prop where
  nodup : M.Nodup
  good : ∀ f ∈ M, f.Nodup ∧ (∀ i ∈ f, i < n) ∧
    (f.length = 3 ∨ f.length = 4 ∨ f.length = 6)
  unique : ∀ f ∈ M, ∀ g ∈ M, f = g ∨ ∃ i ∈ f, i ∉ g
  sep : ∀ i < n, ∀ j < n, i = j ∨ ∃ f ∈ M, i ∈ f ∧ j ∉ f

variable {n : ℕ} {M : Census} {P : Fin n → Point}

theorem valid_ok (hv : valid n M) : DataOK n M := by
  simp [valid,and_assoc] at hv
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2⟩

structure Inventory (P : Fin n → Point) (M : Census) : Prop where
  data : DataOK n M
  represented : ∀ f ∈ M, ∃ x, Facet P x ∧ agrees P f x
  complete : ∀ x, Facet P x ↔ Feasible P x ∧ ∃ f ∈ M, agrees P f x

theorem of_support (hc : closed n M) (hv : valid n M) (hs : Supported P M) :
    Inventory P M := by
  have hh := FacetStars.complete hs (closed_sound hc)
  refine ⟨valid_ok hv,?_,hh⟩
  intro f hf
  obtain ⟨x,hx,he⟩ := hs f hf
  exact ⟨x,(hh x).mpr ⟨hx,f,hf,he⟩,he⟩

theorem Inventory.distinct (h : Inventory P M) : Function.Injective P := by
  intro i j he
  rcases h.data.sep i.val i.isLt j.val j.isLt with hh|⟨f,hf,hi,hj⟩
  · exact Fin.ext hh
  obtain ⟨x,_,hx⟩ := h.represented f hf
  exact (hj ((hx j).mp (by unfold Active; rw [← he]; exact (hx i).mpr hi))).elim

theorem Inventory.enumeration (h : Inventory P M) :
    ∃ e : Fin M.length ≃ {x // Facet P x}, ∀ i, agrees P (M.get i) (e i).val := by
  choose z hz using fun i => h.represented (M.get i) (M.get_mem i)
  let e := fun i => (⟨z i,(hz i).1⟩ : {x // Facet P x})
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      apply List.nodup_iff_injective_get.mp h.data.nodup
      rcases h.data.unique _ (M.get_mem i) _ (M.get_mem j) with hh|⟨k,hk,hn⟩
      · exact hh
      let l : Fin n := ⟨k,((h.data.good _ (M.get_mem i)).2.1 k hk)⟩
      have h₁ : Active P (e i).val l := ((hz i).2 l).mpr hk
      rw [hij] at h₁
      exact (hn (((hz j).2 l).mp h₁)).elim
    · intro x
      obtain ⟨_,f,hf,ha⟩ := (h.complete x.val).mp x.property
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
      refine ⟨i,Subtype.ext (sub_eq_zero.mp (x.property.span _ ?_))⟩
      intro k hk
      rw [sub_dot,hk]
      have h₁ : Active P (e i).val k := ((hz i).2 k).mpr ((ha k).mp hk)
      rw [h₁,sub_self]
  exact ⟨Equiv.ofBijective e he,fun i => (hz i).2⟩

theorem Inventory.card (h : Inventory P M) :
    Nat.card {x // Facet P x} = M.length := by
  obtain ⟨e,_⟩ := h.enumeration
  rw [← Nat.card_congr e,Nat.card_fin]

theorem Inventory.size (h : Inventory P M) {x : Point} {f : Face} (hf : f ∈ M)
    (ha : agrees P f x) : Nat.card {i // Active P x i} = f.length := by
  let e := fun i : {i // Active P x i} =>
    (⟨i.val.val,List.mem_toFinset.mpr ((ha _).mp i.property)⟩ : f.toFinset)
  have he : Function.Bijective e := by
    refine ⟨fun u v huv => Subtype.ext (Fin.ext (congrArg Subtype.val huv)),?_⟩
    intro i
    have hi := List.mem_toFinset.mp i.property
    let j : Fin n := ⟨i.val,(h.data.good _ hf).2.1 _ hi⟩
    exact ⟨⟨j,(ha j).mpr hi⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective e he),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup (h.data.good _ hf).1]

theorem Inventory.no_ten (h : Inventory P M) {x : Point} (hx : Facet P x) :
    Nat.card {i // Active P x i} ≠ 10 := by
  obtain ⟨_,f,hf,ha⟩ := (h.complete x).mp hx
  rw [h.size hf ha]
  rcases (h.data.good _ hf).2.2 with hh|hh|hh <;> omega

end TriOctagon.OuterInventory
