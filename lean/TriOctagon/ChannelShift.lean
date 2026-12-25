module

public import TriOctagon.DelayQueue

/-! Variable travel times on a measured set of channel labels. Work in due
time, before multiplying by any receiving coefficient. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Channel
open MeasureTheory Filter Set PeriodicExchange
open scoped RealInnerProductSpace

variable {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable {θ : X → ℝ} {h : ℝ}

abbrev Whole (μ : Measure X) (A : Type*) [NormedAddCommGroup A] :=
  Lp A 2 (μ.prod (volume : Measure ℝ))

def Future (μ : Measure X) (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] :
    Submodule ℝ (Whole μ A) where
  carrier := {u | ∀ᵐ z ∂μ.prod volume, z.2 ≤ (0:ℝ) → u z = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero A 2 (μ.prod (volume : Measure ℝ))] with z hz _
    exact hz
  add_mem' := by
    intro x y hx hy
    simp only [mem_ofPred_eq] at hx hy ⊢
    filter_upwards [Lp.coeFn_add x y,hx,hy] with z hz hx' hy' ht
    rw [hz,Pi.add_apply,hx' ht,hy' ht,add_zero]
  smul_mem' := by
    intro c x hx
    simp only [mem_ofPred_eq] at hx ⊢
    filter_upwards [Lp.coeFn_smul c x,hx] with z hz hx' ht
    rw [hz,Pi.smul_apply,hx' ht,smul_zero]

def quiet (θ : X → ℝ) (u : Whole μ A) :=
  ∀ᵐ z ∂μ.prod volume, z.2 ≤ θ z.1 → u z = 0

def due (θ : X → ℝ) (u : Whole μ A) :=
  ∀ᵐ z ∂μ.prod volume, θ z.1 < z.2 → u z = 0

omit [SFinite μ] in
theorem separate {u v : Whole μ A} (hu : due θ u) (hv : quiet θ v) : ⟪u,v⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu,hv] with z hx hy
  rcases le_or_gt z.2 (θ z.1) with hz|hz
  · rw [hy hz,inner_zero_right];rfl
  · rw [hx hz,inner_zero_left];rfl

theorem shear (μ : Measure X) [SFinite μ] (ht : Measurable θ) :
    MeasurePreserving (fun z : X × ℝ => (z.1,z.2-θ z.1))
      (μ.prod volume) (μ.prod volume) :=
  MeasurePreserving.skew_product (g:=fun x t => t-θ x) (MeasurePreserving.id μ)
    (measurable_snd.sub (ht.comp measurable_fst))
    (.of_forall fun x => (measurePreserving_sub_right volume (θ x)).map_eq)

def translate (ht : Measurable θ) : Whole μ A →ₗᵢ[ℝ] Whole μ A :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (shear μ ht)

theorem translated (ht : Measurable θ) (u : Whole μ A) :
    ∀ᵐ z ∂μ.prod volume, translate ht u z = u (z.1,z.2-θ z.1) :=
  Lp.coeFn_compMeasurePreserving u (shear μ ht)

theorem translate_comp {δ : X → ℝ} (ht : Measurable θ) (hd : Measurable δ) (u : Whole μ A) :
    translate ht (translate hd u) = translate (ht.add hd) u := by
  apply Lp.ext
  filter_upwards [translated ht (translate hd u),translated (ht.add hd) u,
    (shear μ ht).quasiMeasurePreserving.ae (translated hd u)] with z hz ha hb
  change translate hd u (z.1,z.2-θ z.1) = u (z.1,z.2-θ z.1-δ z.1) at hb
  rw [hz,ha,hb,Pi.add_apply,sub_add_eq_sub_sub]

theorem delayed (ht : Measurable θ) (u : Future μ A) : quiet θ (translate ht u.val) := by
  filter_upwards [translated ht u.val,(shear μ ht).quasiMeasurePreserving.ae
    (show quiet (fun _ => 0) u.val from u.property)] with z hz hu hb
  rw [hz]
  exact hu (sub_nonpos.mpr hb)

def push (ht : Measurable θ) (hp : ∀ x, 0 ≤ θ x) :
    Future μ A →ₗᵢ[ℝ] Future μ A where
  toFun u := ⟨translate ht u.val,by
    change quiet (fun _ => 0) (translate ht u.val)
    filter_upwards [delayed ht u] with z hz h0
    exact hz (h0.trans (hp z.1))⟩
  map_add' u v := Subtype.ext (map_add (translate ht) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (translate ht) c u.val)
  norm_map' u := (translate ht).norm_map u.val

theorem pull (ht : Measurable θ) (hp : ∀ x, 0 ≤ θ x) (u : Future μ A) (hu : quiet θ u.val) :
    ∃ v, push ht hp v = u := by
  have hv : translate ht.neg u.val ∈ Future μ A := by
    change quiet (fun _ => 0) (translate ht.neg u.val)
    filter_upwards [translated ht.neg u.val,(shear μ ht.neg).quasiMeasurePreserving.ae hu]
      with z hz hs h0
    rw [hz]
    apply hs
    change z.2- -θ z.1 ≤ θ z.1
    linarith
  refine ⟨⟨_,hv⟩,Subtype.ext ?_⟩
  change translate ht (translate ht.neg u.val) = u.val
  rw [translate_comp]
  apply Lp.ext
  filter_upwards [translated (ht.add ht.neg) u.val] with z hz
  simpa using hz

omit [SFinite μ] in
theorem partition (θ : X → ℝ) (ht : Measurable θ) (u : Future μ A) :
    ∃ x y : Future μ A, x + y = u ∧ due θ x.val ∧ quiet θ y.val := by
  let S : Set (X × ℝ) := {z | z.2 ≤ θ z.1}
  have hm : MeasurableSet S := measurableSet_le measurable_snd (ht.comp measurable_fst)
  have hi := (Lp.memLp u.val).indicator hm.nullMeasurableSet
  have hf : hi.toLp _ ∈ Future μ A := by
    change quiet (fun _ => 0) (hi.toLp _)
    filter_upwards [hi.coeFn_toLp,show quiet (fun _ => 0) u.val from u.property] with z hz hu h0
    rw [hz]
    by_cases hs : z ∈ S
    · rw [indicator_of_mem hs,hu h0]
    · rw [indicator_of_notMem hs]
  let x : Future μ A := ⟨_,hf⟩
  refine ⟨x,u-x,by abel,?_,?_⟩
  · filter_upwards [hi.coeFn_toLp] with z hz ht'
    change hi.toLp _ z = _
    rw [hz,indicator_of_notMem (show z ∉ S from not_le.mpr ht')]
  · change quiet θ (u.val-hi.toLp _)
    filter_upwards [hi.coeFn_toLp,Lp.coeFn_sub u.val (hi.toLp _)] with z hz hu ht'
    rw [hu,Pi.sub_apply,hz,indicator_of_mem (show z ∈ S from ht'),sub_self]

theorem allowed_iff (ht : Measurable θ) (hp : ∀ x, 0 ≤ θ x) (u : Future μ A) :
    (∀ v, ⟪u,push ht hp v⟫ = 0) ↔ due θ u.val := by
  refine ⟨fun hu => ?_, fun hu v => separate hu (delayed ht v)⟩
  obtain ⟨x,y,hxy,hx,hy⟩ := partition θ ht u
  obtain ⟨v,rfl⟩ := pull ht hp y hy
  have hv := hu v
  have he : ⟪x,push ht hp v⟫ = 0 := separate hx hy
  rw [← hxy,inner_add_left,he,zero_add,inner_self_eq_zero] at hv
  rwa [← hxy,hv,add_zero]

end TriOctagon.Driven.Channel
