module

public import TriOctagon.GridInverse

/-!
# Signed scalar fibers and full two-pass access

SRG Signed Grid Reachability §§4–5. The first-pass range comes from
unrestricted real fields. Only the map before compression has an
ordinary inverse. Endpoint inclusions keep exact zero separate.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Grid
open SignedGrid

def S : Set ℝ := {y | y = 0 ∨ (-v ≤ y ∧ y ≤ -u) ∨ (u ≤ y ∧ y ≤ v)}
def fiber (y : ℝ) : Set ℝ := {q | compress q = y}

private theorem pos_input {q : ℝ} (hq : 0 < q) :
    u ≤ compress q ∧ compress q ≤ v := by
  rw [compress, ite_eq_right hq.ne', ite_eq_left hq]
  exact cap_bounds q

theorem compressed_mem (q : ℝ) : compress q ∈ S := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have hn := pos_input (neg_pos.mpr hq)
    rw [compress_neg] at hn
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inl (by rw [hq, compress_zero])
  · exact Or.inr (Or.inr (pos_input hq))

private theorem cap_right {y : ℝ} (hy : u ≤ y) (hy' : y ≤ v) : compress (y-eps) = y := by
  have hp : 0 < y-eps := by linarith only [f_pos, hy, show f = u-eps from rfl]
  rw [compress, ite_eq_right hp.ne', ite_eq_left hp, cap, sub_add_cancel,
    max_eq_right hy, min_eq_right hy']

theorem scalar_range : Set.range compress = S := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    exact compressed_mem q
  · rintro (rfl | ⟨hv,hu⟩ | ⟨hu,hv⟩)
    · exact ⟨0, compress_zero⟩
    · exact ⟨-(-y-eps), by
        rw [compress_neg, cap_right (by linarith) (by linarith), neg_neg]⟩
    · exact ⟨y-eps, cap_right hu hv⟩

theorem zero_fiber (q : ℝ) : q ∈ fiber 0 ↔ q = 0 := by
  change compress q = 0 ↔ _
  constructor
  · intro h
    rcases lt_trichotomy q 0 with hn | he | hp
    · have hh := (pos_input (neg_pos.mpr hn)).1
      rw [compress_neg, h] at hh
      linarith only [hh,u_pos]
    · exact he
    · linarith only [(pos_input hp).1, h, u_pos]
  · rintro rfl
    exact compress_zero

theorem floor_fibers (q : ℝ) :
    (q ∈ fiber u ↔ 0 < q ∧ q ≤ f) ∧ (q ∈ fiber (-u) ↔ -f ≤ q ∧ q < 0) := by
  refine ⟨positive_floor q, ?_⟩
  change compress q = -u ↔ _
  rw [negative_floor, neg_pos, neg_le]
  exact and_comm

theorem negative_fiber (q y : ℝ) : q ∈ fiber (-y) ↔ -q ∈ fiber y := by
  change compress q = -y ↔ compress (-q) = y
  rw [compress_neg, neg_eq_iff_eq_neg]

private theorem pos_of_member {q y : ℝ} (hy : 0 < y) (hq : q ∈ fiber y) : 0 < q := by
  change compress q = y at hq
  by_contra! hn
  rcases hn.eq_or_lt with hh | hh
  · rw [hh, compress_zero] at hq
    exact hy.ne hq
  · have he := (pos_input (neg_pos.mpr hh)).1
    rw [compress_neg, hq] at he
    linarith only [he,hy,u_pos]

theorem interior_fiber {y : ℝ} (hu : u < y) (hv : y < v) (q : ℝ) :
    q ∈ fiber y ↔ q = y-eps := by
  constructor
  · intro h
    have hp := pos_of_member (u_pos.trans hu) h
    change compress q = y at h
    rw [compress, ite_eq_right hp.ne', ite_eq_left hp, cap] at h
    rcases le_total u (q+eps) with hl | hl
    · rw [max_eq_right hl] at h
      rcases le_total v (q+eps) with hr | hr
      · rw [min_eq_left hr] at h
        exact (hv.ne' h).elim
      · rw [min_eq_right hr] at h
        linarith only [h]
    · rw [max_eq_left hl, min_eq_right u_lt_v.le] at h
      exact (hu.ne h).elim
  · rintro rfl
    exact cap_right hu.le hv.le

theorem negative_interior_fiber {y : ℝ} (hv : -v < y) (hu : y < -u) (q : ℝ) :
    q ∈ fiber y ↔ q = y+eps := by
  have hh := negative_fiber q (-y)
  rw [neg_neg, interior_fiber (y := -y) (by linarith) (by linarith)] at hh
  rw [hh]
  constructor <;> intro h <;> linarith

theorem ceiling_fiber (q : ℝ) : q ∈ fiber v ↔ v-eps ≤ q := by
  constructor
  · intro h
    have hp := pos_of_member (u_pos.trans u_lt_v) h
    change compress q = v at h
    rw [compress, ite_eq_right hp.ne', ite_eq_left hp, cap] at h
    have hm := (le_min_iff.mp h.ge).2
    exact sub_le_iff_le_add.mpr ((le_max_iff.mp hm).resolve_left u_lt_v.not_ge)
  · intro h
    have hp : 0 < q := by linarith only [h,f_pos,u_lt_v,show f = u-eps from rfl]
    change compress q = v
    rw [compress, ite_eq_right hp.ne', ite_eq_left hp, cap]
    exact min_eq_left (le_max_of_le_right (sub_le_iff_le_add.mp h))

theorem negative_ceiling_fiber (q : ℝ) : q ∈ fiber (-v) ↔ q ≤ -(v-eps) := by
  rw [negative_fiber, ceiling_fiber]
  constructor <;> intro h <;> linarith

theorem excluded_fiber {y : ℝ} (hy : y ∉ S) : fiber y = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro q hq
  exact hy (scalar_range ▸ (show y ∈ Set.range compress from ⟨q,hq⟩))

/-! ## Real fields of arbitrary finite positive shape -/

variable {n m : ℕ} [NeZero n] [NeZero m] {a b : ℝ}

def F (a : ℝ) (x : Field n m) : Field n m := fun i => compress (a * P x i)
def allowed (n m : ℕ) : Set (Field n m) := {y | ∀ i, y i ∈ S}
def signed (σ : Field n m) : Prop := ∀ i, σ i = 1 ∨ σ i = -1
def target (σ : Field n m) : Field n m := fun i => σ i * u
def capture (b : ℝ) (σ : Field n m) : Set (Field n m) :=
  {y | ∀ i, 0 < σ i * b * P y i ∧ σ i * b * P y i ≤ f}

def precursor (a : ℝ) (z : Field n m) := inverse (fun i => z i / a)

theorem first_image (ha : 0 < a) (z : Field n m) :
    F a (precursor a z) = fun i => compress (z i) := by
  funext i
  rw [F, precursor, right_inverse]
  rw [mul_div_cancel₀ _ ha.ne']

theorem first_range (ha : 0 < a) : Set.range (F (n:=n) (m:=m) a) = allowed n m := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ i
    exact compressed_mem _
  · intro hy
    have he (i : Cell n m) : ∃ q, compress q = y i :=
      (show y i ∈ Set.range compress by rw [scalar_range]; exact hy i)
    choose z hz using he
    exact ⟨precursor a z, (first_image ha z).trans (funext hz)⟩

theorem noninjective (ha : 0 < a) : ¬ Function.Injective (F (n:=n) (m:=m) a) := by
  intro h
  let x : Field n m := fun _ => f
  let y : Field n m := fun _ => f/2
  have he : F a (precursor a x) = F a (precursor a y) := by
    rw [first_image ha, first_image ha]
    funext i
    exact ((positive_floor f).mpr ⟨f_pos,le_rfl⟩).trans
      ((positive_floor (f/2)).mpr ⟨half_pos f_pos,by linarith only [f_pos]⟩).symm
  have hp := congrArg P (h he)
  rw [precursor, precursor, right_inverse, right_inverse] at hp
  have hq : f/a = (f/2)/a := congrFun hp (0,0)
  field_simp at hq
  linarith only [f_pos, hq]

omit [NeZero n] [NeZero m] in
theorem capture_iff {σ : Field n m} (hs : signed σ) (y : Field n m) :
    F b y = target σ ↔ y ∈ capture b σ := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rcases hs i with h | h
  · simp [F, target, h, positive_floor]
  · simp [F, target, h, negative_floor]

theorem access_iff (ha : 0 < a) {σ : Field n m} (hs : signed σ) :
    (∃ x, F b (F a x) = target σ) ↔ (allowed n m ∩ capture b σ).Nonempty := by
  rw [← first_range ha]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨F a x, ⟨x,rfl⟩, (capture_iff hs _).mp hx⟩
  · rintro ⟨_, ⟨x,rfl⟩, hy⟩
    exact ⟨x, (capture_iff hs _).mpr hy⟩

/-- Existential form of the full union of preimages, with each
coordinate chosen freely in its own scalar fiber. -/
theorem all_precursors (ha : 0 < a) {σ : Field n m} (hs : signed σ) (x : Field n m) :
    F b (F a x) = target σ ↔
      ∃ y ∈ allowed n m ∩ capture b σ, ∃ z : Field n m,
        (∀ i, z i ∈ fiber (y i)) ∧ x = precursor a z := by
  constructor
  · intro hx
    have hy : F a x ∈ allowed n m := by rw [← first_range ha]; exact ⟨x,rfl⟩
    refine ⟨F a x, ⟨hy, (capture_iff hs _).mp hx⟩, fun i => a * P x i, fun i => rfl, ?_⟩
    simp [precursor, ha.ne']
  · rintro ⟨y,hy,z,hz,rfl⟩
    rw [first_image ha, show (fun i => compress (z i)) = y from funext hz]
    exact (capture_iff hs y).mpr hy.2

end TriOctagon.Grid
