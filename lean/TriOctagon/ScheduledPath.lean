module

public import TriOctagon.TransportSystem

/-! Continuous stitching over equal positive time slabs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Schedule
open Set Filter Topology

variable {Z : Type*} [TopologicalSpace Z] {h : ℝ} (u : ℕ → ℝ → Z)

def path (h : ℝ) (u : ℕ → ℝ → Z) (s : ℝ) := u ⌊s/h⌋₊ (s-(⌊s/h⌋₊:ℝ)*h)

omit [TopologicalSpace Z] in
theorem at_slab (hpos : 0 < h) (he : ∀ n, u n h = u (n+1) 0)
    (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 h) :
    path h u (n*h+r) = u n r := by
  unfold path
  rcases lt_or_eq_of_le hr.2 with hl|hr'
  · have hi : ⌊((n:ℝ)*h+r)/h⌋₊ = n := by
      apply (Nat.floor_eq_iff (div_nonneg
        (add_nonneg (by positivity) hr.1) hpos.le)).mpr
      constructor
      · exact (le_div_iff₀ hpos).mpr (by linarith [hr.1])
      · exact (div_lt_iff₀ hpos).mpr (by linarith)
    rw [hi,add_sub_cancel_left]
  · subst r
    have hi : ⌊((n:ℝ)*h+h)/h⌋₊ = n + 1 := by
      rw [show (n:ℝ)*h+h = ((n+1:ℕ):ℝ)*h by push_cast;ring,
        mul_div_cancel_right₀ _ hpos.ne',Nat.floor_natCast]
    rw [hi,he n]
    push_cast
    rw [show (n:ℝ)*h+h-((n:ℝ)+1)*h = 0 by ring]

theorem locate (hpos : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Icc 0 h ∧ t = n*h+r := by
  let n := ⌊t/h⌋₊
  have ha : (n:ℝ)*h ≤ t := (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg ht hpos.le))
  have hb : t < ((n:ℝ)+1)*h := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
  exact ⟨n,t-n*h,⟨by linarith,by linarith⟩,by ring⟩

theorem continuous_path (hpos : 0 < h) (he : ∀ n, u n h = u (n+1) 0)
    (hc : ∀ n, ContinuousOn (u n) (Icc 0 h)) :
    ContinuousOn (path h u) (Ici 0) := by
  let I (n : ℕ) := Icc ((n:ℝ)*h) (n*h+h)
  have hf : LocallyFinite I := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_gt ((x+1)/h)
    refine ⟨Iio (x+1),Iio_mem_nhds (by linarith),(Set.finite_Iio N).subset ?_⟩
    rintro n ⟨t,ht,ht'⟩
    have htn : (n:ℝ) < (x+1)/h :=
      (lt_div_iff₀ hpos).mpr (lt_of_le_of_lt ht.1 ht')
    exact Nat.cast_lt.mp (htn.trans hN)
  have hp : ∀ n, ContinuousOn (path h u) (I n) := by
    intro n
    have hm : MapsTo (fun t => t - n*h) (I n) (Icc 0 h) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    apply ((hc n).comp (continuousOn_id.sub continuousOn_const) hm).congr
    intro t ht
    simpa [Function.comp_def] using at_slab u hpos he n (hm ht)
  apply (hf.continuousOn_iUnion (fun n => isClosed_Icc) hp).mono
  intro t ht
  obtain ⟨n,r,hr,rfl⟩ := locate hpos ht
  exact mem_iUnion.mpr ⟨n,⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 _⟩⟩

end TriOctagon.Driven.Schedule
