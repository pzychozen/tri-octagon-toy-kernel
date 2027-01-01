import TriOctagon.StripLift

/-! Isolated relative returns obstruct commuting interpolations and small roots. -/
noncomputable section
namespace TriOctagon.NoFlow
open Alternating Symmetry Set Filter Topology
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X]

theorem confined {S E : Set X} {P : X → Prop}
    (hs : IsPreconnected S) (hc : IsClosed E) (hi : (S ∩ E).Nonempty)
    (h : ∀ z ∈ S, P z) (hl : ∀ z ∈ E, ∀ᶠ y in 𝓝 z, P y → y ∈ E) : S ⊆ E := by
  let U := interior {y | P y → y ∈ E}
  have hu : E ⊆ U := fun z hz => mem_interior_iff_mem_nhds.mpr (hl z hz)
  intro w hw
  by_contra ho
  obtain ⟨x,hx,he⟩ := hi
  have cov : S ⊆ U ∪ Eᶜ := by
    intro z _
    by_cases t : z ∈ E
    · exact Or.inl (hu t)
    · exact Or.inr t
  obtain ⟨y,hy,hU,hV⟩ := hs U Eᶜ isOpen_interior hc.isOpen_compl cov
    ⟨x,hx,hu he⟩ ⟨w,hw,ho⟩
  exact hV ((show P y → y ∈ E from interior_subset hU) (h y hy))

theorem no_path {x : X} {f a : X → X} {n : ℕ} {E : Set X}
    (ret : f^[n] x = a x) (hc : IsClosed E) (he : x ∈ E) (hs : f x ∉ E)
    (hl : ∀ z ∈ E, ∀ᶠ y in 𝓝 z, f^[n] y = a y → y ∈ E)
    (H : ℝ → X → X) (h : ContinuousOn (fun t => H t x) (Icc 0 1))
    (h0 : H 0 x = x) (h1 : H 1 x = f x)
    (cf : ∀ t ∈ Icc (0:ℝ) 1, Function.Commute (H t) f)
    (ca : ∀ t ∈ Icc (0:ℝ) 1, H t (a x) = a (H t x)) : False := by
  apply hs
  rw [← h1]
  refine confined (P := fun y => f^[n] y = a y) (isPreconnected_Icc.image _ h) hc
    ⟨x,⟨0,by norm_num,h0⟩,he⟩ ?_ hl ⟨1,by norm_num,rfl⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [← (cf t ht).iterate_right n x,ret,ca t ht]

theorem no_quotient_path [T1Space X] {x : X} {f : X → X} {n : ℕ}
    (ret : f^[n] x = x) (sep : f x ≠ x)
    (iso : ∀ᶠ y in 𝓝 x, f^[n] y = y → y = x)
    (H : ℝ → X → X) (h : ContinuousOn (fun t => H t x) (Icc 0 1))
    (h0 : H 0 x = x) (h1 : H 1 x = f x)
    (cf : ∀ t ∈ Icc (0:ℝ) 1, Function.Commute (H t) f) : False := by
  refine no_path (a := id) ret isClosed_singleton (mem_singleton x) sep ?_
    H h h0 h1 cf (fun _ _ => rfl)
  rintro z (rfl : z = x)
  exact iso

def orbit (x : Tri) : Set Tri := {y | ∃ b : ℂ, ‖b‖ = 1 ∧ rotate b x = y}

theorem orbit_closed (x : Tri) : IsClosed (orbit x) := by
  have hc : Continuous (fun b : ℂ => rotate b x) := by
    apply continuous_pi
    intro i
    simp only [rotate]
    fun_prop
  have he : orbit x = (fun b : ℂ => rotate b x) '' Metric.sphere 0 1 := by
    ext y
    simp [orbit]
  rw [he]
  exact ((isCompact_sphere (0:ℂ) 1).image hc).isClosed

theorem orbit_self (x : Tri) : x ∈ orbit x :=
  ⟨1,norm_one,by funext i; simp [rotate]⟩

theorem modulus_separates {x y : Tri} (sep : ∃ i, ‖y i‖ ≠ ‖x i‖) : y ∉ orbit x := by
  rintro ⟨b,hb,rfl⟩
  obtain ⟨i,hi⟩ := sep
  exact hi (by simp [rotate,hb])

def bearing (y : Tri) := y 0 / (‖y 0‖ : ℂ)
def slice (y : Tri) := rotate (conj (bearing y)) y
variable {x y z : Tri} {p : Model} {n : ℕ}

theorem unit (h : y 0 ≠ 0) : ‖bearing y‖ = 1 := by
  rw [bearing,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem unslice (h : y 0 ≠ 0) : rotate (bearing y) (slice y) = y := by
  funext i
  simp only [slice,rotate,← mul_assoc,Alternating.mul_conj (unit h),one_mul]

theorem slice_im (y : Tri) : (slice y 0).im = 0 := by
  rw [slice,rotate,bearing,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
    mul_comm (conj _) _,Complex.mul_conj]
  simp

theorem center (hx : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ)) (hz : z ∈ orbit x) :
    z 0 ≠ 0 ∧ slice z = x := by
  obtain ⟨b,hb,rfl⟩ := hz
  obtain ⟨r,hr,he⟩ := hx
  have h : bearing (rotate b x) = b := by
    rw [bearing,rotate,he,norm_mul,hb,one_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨?_,?_⟩
  · rw [rotate,he]
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hb]; norm_num)) (by positivity)
  · funext i
    rw [slice,h,rotate,rotate,← mul_assoc,mul_comm (conj b),Alternating.mul_conj hb,one_mul]

theorem slice_cont (h : z 0 ≠ 0) : ContinuousAt slice z := by
  rw [continuousAt_pi]
  intro i
  unfold slice rotate bearing
  have hn : (‖z 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  apply ContinuousAt.mul _ (continuous_apply i).continuousAt
  apply Complex.continuous_conj.continuousAt.comp
  fun_prop (disch := assumption)

def Live (p : Model) (n : ℕ) (x : Tri) : Prop := ∀ j < n, regular p ((F p)^[j] x)

theorem rotates_near (h : Live p n x) :
    ∀ᶠ y in 𝓝 x, ∀ b : ℂ, ‖b‖ = 1 →
      (F p)^[n] (rotate b y) = rotate b ((F p)^[n] y) := by
  induction n generalizing x with
  | zero => exact Eventually.of_forall fun _ _ _ => rfl
  | succ n ih =>
    have hx : regular p x := h 0 (by omega)
    have hm : Live p n (F p x) := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact h _ (by omega)
    filter_upwards [StripLift.open_regular hx,(F_diff hx).continuousAt.eventually (ih hm)]
      with y hy hs
    intro b hb
    rw [Function.iterate_succ_apply,F_rotate hy hb,Function.iterate_succ_apply,hs b hb]

variable {c : ℂ}

def Isolated (p : Model) (n : ℕ) (x : Tri) (c : ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, (y 0).im = 0 → (F p)^[n] y = rotate c y → y = x

theorem orbit_isolated (hx : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ))
    (hlive : Live p n x) (hi : Isolated p n x c) (z : Tri) (hz : z ∈ orbit x) :
    ∀ᶠ y in 𝓝 z, (F p)^[n] y = rotate c y → y ∈ orbit x := by
  obtain ⟨hn,he⟩ := center hx hz
  have ht : Tendsto slice (𝓝 z) (𝓝 x) := by
    rw [← he]
    exact slice_cont hn
  have h0 : ∀ᶠ y : Tri in 𝓝 z, y 0 ≠ 0 := (continuous_apply _).continuousAt.eventually_ne hn
  filter_upwards [ht.eventually hi, ht.eventually (rotates_near hlive), h0] with y hy hv h
  intro ret
  have hr : (F p)^[n] (slice y) = rotate c (slice y) := by
    have hh : rotate (bearing y) ((F p)^[n] (slice y)) = rotate c (rotate (bearing y) (slice y)) := by
      rw [← hv _ (unit h),unslice h,ret]
    funext i
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖bearing y‖ ≠ 0 by rw [unit h]; norm_num))
    rw [show bearing y * _ = c * (bearing y * slice y i) from congrFun hh i,rotate,mul_left_comm]
  exact ⟨bearing y,unit h,by rw [← hy (slice_im _) hr,unslice h]⟩

theorem no_lab_path (hx : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ))
    (hlive : Live p n x) (hi : Isolated p n x c)
    (ret : (F p)^[n] x = rotate c x) (sep : ∃ i, ‖F p x i‖ ≠ ‖x i‖)
    (H : ℝ → Tri → Tri) (h : ContinuousOn (fun t => H t x) (Icc 0 1))
    (h0 : H 0 x = x) (h1 : H 1 x = F p x)
    (cf : ∀ t ∈ Icc (0:ℝ) 1, Function.Commute (H t) (F p))
    (ca : ∀ t ∈ Icc (0:ℝ) 1, H t (rotate c x) = rotate c (H t x)) : False :=
  no_path ret (orbit_closed x) (orbit_self x) (modulus_separates sep)
    (orbit_isolated hx hlive hi) H h h0 h1 cf ca

theorem no_small_roots (hx : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ))
    (hlive : Live p n x) (hi : Isolated p n x c)
    (ret : (F p)^[n] x = rotate c x) (sep : ∃ i, ‖F p x i‖ ≠ ‖x i‖)
    (hc : ‖c‖ = 1) :
    ∀ᶠ y in 𝓝 x, ∀ (g : Tri → Tri) (m : ℕ), g x = y →
      (∀ b : ℂ, ‖b‖ = 1 → g (rotate b x) = rotate b (g x)) → g^[m] ≠ F p := by
  filter_upwards [orbit_isolated hx hlive hi x (orbit_self x)] with y hy
  rintro g m rfl he hroot
  have cf : Function.Commute g (F p) := by
    rw [← hroot]
    exact (Function.Commute.refl g).iterate_right m
  obtain ⟨b,hb,heq⟩ := hy (by rw [← cf.iterate_right n x,ret,he _ hc])
  apply modulus_separates sep
  rw [← hroot]
  clear hroot
  induction m with
  | zero => exact orbit_self x
  | succ k ih =>
    obtain ⟨a,ha,he'⟩ := ih
    refine ⟨a*b,by simp [ha,hb],?_⟩
    rw [Function.iterate_succ_apply',← he',he _ ha,← heq]
    funext i
    simp only [rotate,mul_assoc]

theorem semigroup_fraction {Y : Type*} (H : ℝ → Y → Y)
    (h0 : H 0 = id)
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → H (s+t) = H s ∘ H t)
    (m : ℕ) : (H (1 / ((m:ℝ)+1)))^[m+1] = H 1 := by
  let t : ℝ := 1 / ((m:ℝ)+1)
  have hi (j : ℕ) : (H t)^[j] = H (t * j) := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Function.iterate_succ,ih,Nat.cast_succ,mul_add,mul_one,law]
      · unfold t; positivity
      · unfold t; positivity
  have he : t * ((m+1:ℕ):ℝ) = 1 := by
    unfold t
    rw [Nat.cast_succ,one_div,inv_mul_cancel₀ (by positivity)]
  exact (hi (m+1)).trans (congrArg H he)

/-- Even continuity from the right at zero on one state suffices. -/
theorem no_lab_semigroup (hx : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ))
    (hlive : Live p n x) (hi : Isolated p n x c)
    (ret : (F p)^[n] x = rotate c x) (sep : ∃ i, ‖F p x i‖ ≠ ‖x i‖)
    (hc : ‖c‖ = 1) (H : ℝ → Tri → Tri)
    (h0 : H 0 = id) (h1 : H 1 = F p)
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → H (s+t) = H s ∘ H t)
    (he : ∀ t : ℝ, 0 < t → ∀ b : ℂ, ‖b‖ = 1 → H t (rotate b x) = rotate b (H t x))
    (hc0 : Tendsto (fun t => H t x) (𝓝[>] (0:ℝ)) (𝓝 x)) : False := by
  have ht : Tendsto (fun j : ℕ => 1 / ((j:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => show 0 < 1 / ((j:ℝ)+1) by positivity⟩
  obtain ⟨m,hm⟩ := ((hc0.comp ht).eventually (no_small_roots hx hlive hi ret sep hc)).exists
  exact hm (H (1 / ((m:ℝ)+1))) (m+1) rfl (he _ (by positivity))
    ((semigroup_fraction H h0 law m).trans h1)

/-- The coordinates in the seven-real-variable interval test, grouped as ℂ³ × ℝ. -/
def twist (a : ℝ) := Complex.exp (a * Complex.I)

def ZeroAt (p : Model) (n : ℕ) (w : Tri × ℝ) : Prop :=
  (w.1 0).im = 0 ∧ (F p)^[n] w.1 = rotate (twist w.2) w.1

theorem from_joint_box {a : ℝ} {B : Set (Tri × ℝ)}
    (hb : B ∈ 𝓝 (x,a)) (hu : ∀ w ∈ B, ZeroAt p n w → w = (x,a)) :
    Isolated p n x (twist a) := by
  have h : ContinuousAt (fun y : Tri => (y,a)) x := by fun_prop
  have hv : ∀ᶠ y in 𝓝 x, (y,a) ∈ B := h.preimage_mem_nhds hb
  filter_upwards [hv] with y hy
  intro hz hr
  exact congrArg Prod.fst (hu (y,a) hy ⟨hz,hr⟩)

theorem certified_no_flow {a : ℝ} {B : Set (Tri × ℝ)}
    (hb : B ∈ 𝓝 (x,a)) (hu : ∀ w ∈ B, ZeroAt p n w → w = (x,a))
    (hz : ZeroAt p n (x,a)) (hx : 0 < (x 0).re) (hlive : Live p n x)
    (sep : ∃ i, ‖F p x i‖ ≠ ‖x i‖)
    (H : ℝ → Tri → Tri) (h0 : H 0 = id) (h1 : H 1 = F p)
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → H (s+t) = H s ∘ H t)
    (he : ∀ t : ℝ, 0 < t → ∀ b : ℂ, ‖b‖ = 1 → H t (rotate b x) = rotate b (H t x))
    (hc0 : Tendsto (fun t => H t x) (𝓝[>] (0:ℝ)) (𝓝 x)) : False := by
  have h : (x 0).im = 0 := hz.1
  have hx' : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ) := ⟨_,hx,by apply Complex.ext <;> simp [h]⟩
  exact no_lab_semigroup hx' hlive (from_joint_box hb hu) hz.2 sep
    (Complex.norm_exp_ofReal_mul_I a) H h0 h1 law he hc0

theorem live_cont (hlive : Live p n x) : ContinuousAt ((F p)^[n]) x := by
  induction n generalizing x with
  | zero => exact continuousAt_id
  | succ n ih =>
    have hx : regular p x := hlive 0 (by omega)
    have hm : Live p n (F p x) := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact hlive _ (by omega)
    rw [Function.iterate_succ]
    exact (ih hm).comp (F_diff hx).continuousAt

theorem angle_local (a : ℝ) :
    ContinuousAt (fun b : ℂ => a + (b / twist a).arg) (twist a) ∧
    (a + (twist a / twist a).arg) = a ∧
    ∀ b : ℂ, ‖b‖ = 1 → twist (a + (b / twist a).arg) = b := by
  have hn : twist a ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_,by simp [hn],?_⟩
  · apply continuousAt_const.add
    apply ContinuousAt.comp (f := fun b => b / twist a) (g := Complex.arg)
    · apply Complex.continuousAt_arg
      simp [hn]
    · fun_prop
  · intro b hb
    have ht : ‖twist a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
    have hr := Complex.norm_mul_exp_arg_mul_I (b / twist a)
    rw [norm_div,hb,ht,div_one,Complex.ofReal_one,one_mul] at hr
    rw [twist,Complex.ofReal_add,add_mul,Complex.exp_add,hr]
    exact mul_div_cancel₀ _ hn

theorem variable_twist_isolated {a : ℝ} {B : Set (Tri × ℝ)}
    (hb : B ∈ 𝓝 (x,a)) (hu : ∀ w ∈ B, ZeroAt p n w → w = (x,a))
    (hz : ZeroAt p n (x,a)) (hx : 0 < (x 0).re) (hlive : Live p n x) :
    ∀ᶠ y in 𝓝 x, (F p)^[n] y ∈ orbit y → y ∈ orbit x := by
  have hh : (x 0).im = 0 := hz.1
  have hx' : ∃ r : ℝ, 0 < r ∧ x 0 = (r:ℂ) := ⟨_,hx,by apply Complex.ext <;> simp [hh]⟩
  obtain ⟨hn,hx0⟩ := center hx' (orbit_self x)
  let ratio (y : Tri) := (F p)^[n] y 0 / y 0
  have he : ratio x = twist a := by
    have hz' : (F p)^[n] x = rotate (twist a) x := hz.2
    unfold ratio
    rw [hz',rotate,mul_div_cancel_right₀ _ hn]
  have hrat : ContinuousAt ratio x :=
    ((continuous_apply _).continuousAt.comp (live_cont hlive)).div
      (continuous_apply _).continuousAt hn
  obtain ⟨hg,hg0,hgt⟩ := angle_local a
  let phi (y : Tri) := a + (ratio y / twist a).arg
  have hphi : ContinuousAt phi x := by
    apply ContinuousAt.comp (f := ratio) (g := fun b => a + (b / twist a).arg) _ hrat
    rwa [he]
  have ht : Tendsto (fun y => (slice y, phi y)) (𝓝 x) (𝓝 (x,a)) := by
    have ht' : ContinuousAt (fun y => (slice y, phi y)) x :=
      (slice_cont hn).prodMk_nhds hphi
    have he' : phi x = a := by unfold phi; rw [he,hg0]
    simpa only [ContinuousAt,hx0,he'] using ht'
  have hv : ∀ᶠ y in 𝓝 x, (slice y,phi y) ∈ B := ht.eventually (eventually_mem_set.mpr hb)
  have h0 : ∀ᶠ y : Tri in 𝓝 x, y 0 ≠ 0 := (continuous_apply _).continuousAt.eventually_ne hn
  filter_upwards [hv,rotates_near hlive,h0] with y hy hl h
  rintro ⟨b,b1,hyb⟩
  have hb' : twist (phi y) = b := by
    unfold phi ratio
    rw [← hyb,rotate,mul_div_cancel_right₀ _ h,hgt _ b1]
  have hr : (F p)^[n] (slice y) = rotate (twist (phi y)) (slice y) := by
    rw [hb',slice,hl _ (by simp [unit h]),← hyb]
    funext i
    exact mul_left_comm _ _ _
  have hy' : slice y = x := congrArg Prod.fst (hu _ hy ⟨slice_im y,hr⟩)
  exact ⟨bearing y,unit h,by rw [← hy',unslice h]⟩

theorem quotient_isolated {Q : Type*} [TopologicalSpace Q]
    (π : Tri → Q) (f : Q → Q)
    (hopen : ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x))
    (hcollapse : ∀ y ∈ orbit x, π y = π x)
    (hfix : ∀ᶠ y in 𝓝 x, f^[n] (π y) = π y → (F p)^[n] y ∈ orbit y)
    (iso : ∀ᶠ y in 𝓝 x, (F p)^[n] y ∈ orbit y → y ∈ orbit x) :
    ∀ᶠ q in 𝓝 (π x), f^[n] q = q → q = π x := by
  apply Filter.mem_of_superset (hopen _ (hfix.and iso))
  rintro q ⟨y,⟨hy,he⟩,rfl⟩ hf
  exact hcollapse _ (he (hy hf))

end TriOctagon.NoFlow
