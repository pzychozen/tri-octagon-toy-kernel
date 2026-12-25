module

public import TriOctagon.OuterCases

/-! Scale-normalized physical coordinates and exact A–B classification
of the 42 affine exits. The embedded chart stores 24 times both intercept
and slope, in units (X,Y/√3,Z). -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterEnvelope
open Shell RidgeClosure FacetStars OuterSigns OuterInventory OuterData OuterCases
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def A : ℝ := 1/2
def T : ℝ := 3*(Real.sqrt 2-1)/2
def B : ℝ := (1+Real.sqrt 2)/2

theorem ordering : A < T ∧ T < B := by
  unfold A T B
  constructor <;> linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]

def restore (w : Point) : Point := (w.1/48,Real.sqrt 3*w.2.1/48,w.2.2/48)
def pull (z : Point) : Point := (48*z.1,48*z.2.1/Real.sqrt 3,48*z.2.2)
theorem dual (z w : Point) : dot (pull z) (restore w) = dot z w := by
  simp only [pull,restore,dot]
  field_simp

def endpoint (a : Q) (p : Segment) : V :=
  (plus (times (2,0) p.1.1) (times a p.2.1),
   plus (times (2,0) p.1.2.1) (times a p.2.2.1),
   plus (times (2,0) p.1.2.2) (times a p.2.2.2))

def atIndex (a b : Q) (i : ℕ) : Segment :=
  let p := lines.getD i 0
  (endpoint a p,endpoint b p)

def field (x : ℝ) (i : Fin 42) :=
  let p := lines.getD i.val 0
  restore ((2:ℝ) • vec p.1 + (2*x) • vec p.2)

theorem interpolate (a b : Q) (t : ℝ) (i : Fin 42) :
    restore (interp (atIndex a b i.val) t) =
      field ((1-t)*(val a/2)+t*(val b/2)) i := by
  unfold field
  apply congrArg restore
  have ht : val (2,0) = 2 := by norm_num [val]
  simp only [atIndex,endpoint,interp,vec,plus_val,times_val,ht,
    Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨by ring,by ring,by ring⟩

def direct (a b : Q) (rows : List Segment) :=
  (List.range 42).all fun i => decide (rows.getD i 0 = atIndex a b i)
def reduced (a : Q) (rows : List Segment) :=
  ((List.range 18).all fun j => (List.range 42).any fun i => decide (rows.getD j 0 = atIndex a a i)) &&
  ((List.range 42).all fun i => (List.range 18).any fun j => decide (rows.getD j 0 = atIndex a a i))

theorem direct_match :
    direct (1,0) (-3,3) rowsC1 ∧ direct (-3,3) (-3,3) rowsT ∧ direct (-3,3) (1,1) rowsC2 := by
  decide +kernel
theorem reduced_match : reduced (1,0) rowsA ∧ reduced (1,1) rowsB := by decide +kernel

variable {n : ℕ} {rows : List Segment} {M : Census} {a b : Q} {t x : ℝ}
def position (n : ℕ) (rows : List Segment) (t : ℝ) (i : Fin n) := restore (generators n rows t i)

theorem direct_eq (h : direct a b rows) (t : ℝ) :
    position 42 rows t = field ((1-t)*(val a/2)+t*(val b/2)) := by
  simp only [direct,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  funext i
  rw [position,generators,h _ i.isLt,interpolate]

theorem reduced_eq (h : reduced a rows) (t : ℝ) :
    Set.range (position 18 rows t) = Set.range (field (val a/2)) := by
  simp [reduced] at h
  have hh (i : Fin 42) (j : Fin 18) (he : rows.getD j.val 0 = atIndex a a i.val) :
      position 18 rows t j = field (val a/2) i := by
    rw [position,generators,he,interpolate,show (1-t)*(val a/2)+t*(val a/2)=val a/2 by ring]
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi,he⟩ := h.1 _ j.isLt
    exact ⟨⟨i,hi⟩,(hh ⟨i,hi⟩ j he).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj,he⟩ := h.2 _ i.isLt
    exact ⟨⟨j,hj⟩,hh i ⟨j,hj⟩ he⟩

theorem physical (h : Inventory (generators n rows t) M)
    (hc : closed n M) (hv : valid n M) : Inventory (position n rows t) M := by
  apply of_support hc hv
  intro f hf
  obtain ⟨z,hz,he⟩ := h.represented f hf
  refine ⟨pull z,fun i => ?_,fun i => ?_⟩
  · rw [position,dual]
    exact hz.valid i
  · unfold Active
    rw [position,dual]
    exact he i

theorem match_open (h : direct a b rows) (hc : closed 42 M) (hv : valid 42 M)
    (hE : ∀ {t : ℝ}, t ∈ Set.Ioo (0:ℝ) 1 → Inventory (generators 42 rows t) M)
    (hx : x ∈ Set.Ioo (val a/2) (val b/2)) : Inventory (field x) M := by
  obtain ⟨hl,hr⟩ := hx
  have hd := sub_pos.mpr (hl.trans hr)
  let u := (x-val a/2)/(val b/2-val a/2)
  have hu : u ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hl) hd,(div_lt_one hd).mpr (by linarith)⟩
  have hh := physical (hE hu) hc hv
  rw [direct_eq h] at hh
  have he : (1-u)*(val a/2)+u*(val b/2) = x := by
    unfold u
    linear_combination div_mul_cancel₀ (x-val a/2) hd.ne'
  rwa [he] at hh

theorem levels : val (1,0)/2 = A ∧ val (-3,3)/2 = T ∧ val (1,1)/2 = B := by
  norm_num [val,A,T,B]
  ring

theorem first (hx : x ∈ Set.Ioo A T) : Inventory (field x) facesC1 :=
  match_open direct_match.1 closedC1 validC1 (fun ht => caseC1 ht) (by
    rw [levels.1,levels.2.1]; exact hx)

theorem last (hx : x ∈ Set.Ioo T B) : Inventory (field x) facesC2 :=
  match_open direct_match.2.2 closedC2 validC2 (fun ht => caseC2 ht) (by
    rw [levels.2.1,levels.2.2]; exact hx)

theorem event : Inventory (field T) facesT := by
  have hh := physical (caseT (t := 1/2) (by constructor <;> norm_num)) closedT validT
  rw [direct_eq direct_match.2.1,levels.2.1,
    show (1-1/2)*T+1/2*T=T by ring] at hh
  exact hh

def Realized (x : ℝ) (n : ℕ) (M : Census) :=
  ∃ Q : Fin n → Point, Set.range Q = Set.range (field x) ∧ Inventory Q M

theorem left_endpoint : Realized A 18 facesA := by
  exact ⟨_,by rw [reduced_eq reduced_match.1,levels.1],
    physical (caseA (t:=1/2) (by constructor <;> norm_num)) closedA validA⟩

theorem right_endpoint : Realized B 18 facesB := by
  exact ⟨_,by rw [reduced_eq reduced_match.2,levels.2.2],
    physical (caseB (t:=1/2) (by constructor <;> norm_num)) closedB validB⟩

theorem transport {Q : Fin n → Point} {z : Point}
    (he : Set.range Q = Set.range (field x)) : Facet Q z ↔ Facet (field x) z := by
  have cover (i : Fin n) : ∃ j, field x j = Q i := by
    change Q i ∈ Set.range (field x)
    rw [← he]
    exact ⟨i,rfl⟩
  have rev (i : Fin 42) : ∃ j, Q j = field x i := by
    change field x i ∈ Set.range Q
    rw [he]
    exact ⟨i,rfl⟩
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj⟩ := rev i
      rw [← hj]; exact h.valid _
    · intro d hd
      apply h.span
      intro i hi
      obtain ⟨j,hj⟩ := cover i
      rw [← hj]
      exact hd _ (by unfold Active; rw [hj]; exact hi)
  · intro h
    constructor
    · intro i
      obtain ⟨j,hj⟩ := cover i
      rw [← hj]; exact h.valid _
    · intro d hd
      apply h.span
      intro i hi
      obtain ⟨j,hj⟩ := rev i
      rw [← hj]
      exact hd _ (by unfold Active; rw [hj]; exact hi)

def positions (x : ℝ) (z : Point) := {p | p ∈ Set.range (field x) ∧ dot z p = 1}
def counts (x : ℝ) := ((Set.range (field x)).ncard,Nat.card {z // Facet (field x) z})

theorem Realized.counts_eq (h : Realized x n M) : counts x = (n,M.length) := by
  obtain ⟨Q,he,hi⟩ := h
  have ha : Facet Q = Facet (field x) := funext fun _ => propext (transport he)
  rw [counts,← he,Set.ncard_range_of_injective hi.distinct,Nat.card_fin,← ha,hi.card]

theorem Realized.maximal (h : Realized x n M) {z : Point} (hz : Facet (field x) z) :
    ∃ f ∈ M, (positions x z).ncard = f.length ∧
      (f.length = 3 ∨ f.length = 4 ∨ f.length = 6) := by
  obtain ⟨Q,he,hi⟩ := h
  obtain ⟨_,f,hf,ha⟩ := (hi.complete z).mp ((transport he).mpr hz)
  let V := fun i : {i // Active Q z i} => Q i.val
  have hv : Function.Injective V := fun _ _ h => Subtype.ext (hi.distinct h)
  have hr : positions x z = Set.range V := by
    unfold positions
    rw [← he]
    ext p
    constructor
    · rintro ⟨⟨i,rfl⟩,hp⟩
      exact ⟨⟨i,hp⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i.val,rfl⟩,i.property⟩
  exact ⟨f,hf,by rw [hr,Set.ncard_range_of_injective hv,hi.size hf ha],(hi.data.good _ hf).2.2⟩

theorem value_of_event {w : ℝ} (hw : 0 < w) (t : ℝ) :
    t/w = T ↔ t = 3*((Real.sqrt 2-1)/2*w) := by
  rw [div_eq_iff hw.ne',T]
  ring_nf

theorem classification :
    counts A = (18,32) ∧ (∀ x ∈ Set.Ioo A T, counts x = (42,56)) ∧
    counts T = (42,44) ∧ (∀ x ∈ Set.Ioo T B, counts x = (42,50)) ∧ counts B = (18,20) := by
  have hs := sizes
  unfold histogram at hs
  simp only [Prod.mk.injEq] at hs
  refine ⟨left_endpoint.counts_eq.trans ?_,fun x hx => ?_,?_,fun x hx => ?_,
    right_endpoint.counts_eq.trans ?_⟩
  · rw [hs.1.1]
  · have h : Realized x 42 facesC1 := ⟨_,rfl,first hx⟩
    rw [h.counts_eq,hs.2.1.1]
  · have h : Realized T 42 facesT := ⟨_,rfl,event⟩
    rw [h.counts_eq,hs.2.2.1.1]
  · have h : Realized x 42 facesC2 := ⟨_,rfl,last hx⟩
    rw [h.counts_eq,hs.2.2.2.1.1]
  · rw [hs.2.2.2.2.1]

theorem recognized (hx : x ∈ Set.Icc A B) : ∃ n M, Realized x n M := by
  rcases hx.1.eq_or_lt with h|hl
  · rw [← h]; exact ⟨_,_,left_endpoint⟩
  rcases hx.2.eq_or_lt with h|hu
  · rw [h]; exact ⟨_,_,right_endpoint⟩
  rcases lt_trichotomy x T with h|h|h
  · exact ⟨42,facesC1,_,rfl,first ⟨hl,h⟩⟩
  · rw [h]; exact ⟨42,facesT,_,rfl,event⟩
  · exact ⟨42,facesC2,_,rfl,last ⟨h,hu⟩⟩

theorem no_ten (hx : x ∈ Set.Icc A B) {z : Point} (hz : Facet (field x) z) :
    (positions x z).ncard ≠ 10 := by
  obtain ⟨n,M,h⟩ := recognized hx
  obtain ⟨f,_,he,hf⟩ := h.maximal hz
  rw [he]
  rcases hf with h|h|h <;> omega

/-- Equal maximal supports at two parameter values in a given chamber,
expressed in terms of the original branch labels. -/
theorem inventory_eq {x y : ℝ} (hx : Inventory (field x) M) (hy : Inventory (field y) M)
    (s : Set (Fin 42)) :
    (∃ z, Facet (field x) z ∧ {i | Active (field x) z i} = s) ↔
    (∃ z, Facet (field y) z ∧ {i | Active (field y) z i} = s) := by
  suffices hh : ∀ u, Inventory (field u) M →
      ((∃ z, Facet (field u) z ∧ {i | Active (field u) z i} = s) ↔
        ∃ f ∈ M, {i : Fin 42 | i.val ∈ f} = s) from
    (hh x hx).trans (hh y hy).symm
  intro u h
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨_,f,hf,he⟩ := (h.complete _).mp hz
    exact ⟨f,hf,Set.ext fun i => (he i).symm⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨z,hz,he⟩ := h.represented f hf
    exact ⟨z,hz,Set.ext he⟩

theorem unique_interior_partition (hx : x ∈ Set.Ioo A B) :
    (counts x = (42,56) ↔ x < T) ∧ (counts x = (42,44) ↔ x = T) ∧
    (counts x = (42,50) ↔ T < x) := by
  rcases lt_trichotomy x T with h|h|h
  · rw [classification.2.1 _ ⟨hx.1,h⟩]
    simp [h,h.ne,not_lt.mpr h.le]
  · rw [h,classification.2.2.1]; simp
  · rw [classification.2.2.2.1 _ ⟨h,hx.2⟩]
    simp [h,h.ne',not_lt.mpr h.le]

end TriOctagon.OuterEnvelope
