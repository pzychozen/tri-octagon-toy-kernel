module

public import TriOctagon.D1Division

/-! Analytic division across the three pairwise-equality planes, including
their common intersection. The same extension is usable for all h. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology

def gap (i j : Site) (p : Param) := p.2 i - p.2 j
def axis (i : Site) : Param := (0,fun k => if k = i then 1 else 0)
def copySite (i j : Site) : Param →L[ℝ] Param where
  toFun p := (p.1,fun k => if k = i then p.2 j else p.2 k)
  map_add' p q := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases he : k = i <;> simp [he]
  map_smul' c p := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases he : k = i <;> simp [he]
  cont := by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    intro k
    by_cases he : k = i <;> simp only [he,ite_true,ite_false] <;> fun_prop

theorem copy_bound (i j : Site) : ‖copySite i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul,Prod.norm_def,Prod.norm_def]
  refine max_le_max le_rfl ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  change ‖if k = i then p.2 j else p.2 k‖ ≤ ‖p.2‖
  split <;> exact norm_le_pi_norm _ _

theorem axis_bound (i : Site) : ‖axis i‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (by simp [axis]) ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  simp only [axis]
  split <;> norm_num

theorem gap_copy (h : ℝ) (i j : Site) (x : Param) :
    x - copySite i j x = gap i j ((h,0)+x) • axis i := by
  refine Prod.ext (by simp [axis,copySite]) (funext fun k => ?_)
  by_cases he : k = i <;> simp [axis,copySite,he,gap]

theorem direction (x v : Param) :
    Tendsto (fun t : ℝ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0

theorem moved_gap (x v : Param) (i j : Site) (t : ℝ) :
    gap i j (x+t • v) = gap i j x + t*gap i j v := by
  change x.2 i + t*v.2 i - (x.2 j+t*v.2 j) = (x.2 i-x.2 j)+t*(v.2 i-v.2 j)
  ring

theorem off_plane (x : Param) {v : Param} {i j : Site} (hv : gap i j v ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, gap i j (x+t • v) ≠ 0 := by
  by_cases he : gap i j x = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [moved_gap,he,zero_add]
    exact mul_ne_zero ht hv
  have hc : Continuous (gap i j) := by unfold gap; fun_prop
  exact ((hc.tendsto x).comp (direction x v)).eventually_ne he

def quotient (i j : Site) (f : Param → ℝ) (p : Param) : ℝ :=
  limUnder (𝓝[≠] (0:ℝ)) (fun t => f (p+t • axis i) / gap i j (p+t • axis i))

def Vanish (a : Param) (f : Param → ℝ) (i j : Site) :=
  ∀ᶠ x in 𝓝 a, gap i j x = 0 → f x = 0

theorem divide {h : ℝ} {f : Param → ℝ} (hf : AnalyticAt ℝ f (h,0))
    {i j : Site} (hij : i ≠ j) (hv : Vanish (h,0) f i j) :
    AnalyticAt ℝ (quotient i j f) (h,0) ∧
      ∀ᶠ p in 𝓝 (h,(0:Vec)), f p = gap i j p * quotient i j f p := by
  obtain ⟨g,hg,he⟩ := linear_division hf (copy_bound i j) (axis_bound i)
    (gap_copy h i j) hv (by intro x; simp [copySite,gap,Ne.symm hij])
  have hv' : gap i j (axis i) ≠ 0 := by simp [axis,gap,Ne.symm hij]
  have hm : g =ᶠ[𝓝 (h,(0:Vec))] quotient i j f := by
    filter_upwards [eventually_eventually_nhds.mpr he,hg.eventually_analyticAt] with p hp hgp
    symm
    apply Tendsto.limUnder_eq
    refine (hgp.continuousAt.tendsto.comp (direction p (axis i))).congr' ?_
    filter_upwards [(direction p (axis i)).eventually hp,off_plane p hv'] with t ht hn
    rw [ht]
    exact (mul_div_cancel_left₀ _ hn).symm
  refine ⟨hg.congr hm,?_⟩
  filter_upwards [he,hm] with p hp hq
  rw [hp,hq]

theorem inherit_zero {a : Param} {f g : Param → ℝ} {i j k l : Site}
    (hg : AnalyticAt ℝ g a)
    (he : ∀ᶠ p in 𝓝 a, f p = gap i j p * g p) (hf : Vanish a f k l)
    {v : Param} (h₁ : gap i j v ≠ 0) (h₂ : gap k l v = 0) : Vanish a g k l := by
  unfold Vanish at *
  filter_upwards [eventually_eventually_nhds.mpr (he.and hf),hg.eventually_analyticAt]
    with p hp hpg
  intro hz
  have ht := direction p v
  apply tendsto_nhds_unique (hpg.continuousAt.tendsto.comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually hp,off_plane p h₁] with t hu hn
  have hu' := hu.2 (by rw [moved_gap,hz,h₂,mul_zero,add_zero])
  rw [hu.1] at hu'
  exact ((mul_eq_zero.mp hu').resolve_left hn).symm

def dividedRate (y : Param → Unknown) :=
  quotient 2 0 (quotient 1 2 (quotient 0 1 (fun p => (y p).2)))

theorem factor_all {h : ℝ} {f : Param → ℝ} (hf : AnalyticAt ℝ f (h,0))
    (hv : ∀ i j, i ≠ j → Vanish (h,0) f i j) :
    let s := quotient 2 0 (quotient 1 2 (quotient 0 1 f))
    AnalyticAt ℝ s (h,0) ∧ ∀ᶠ p in 𝓝 (h,(0:Vec)), f p = A p.2 * s p := by
  have n01 : (0:Site) ≠ 1 := by decide
  have n12 : (1:Site) ≠ 2 := by decide
  have n20 : (2:Site) ≠ 0 := by decide
  obtain ⟨h₁,e₁⟩ := divide hf n01 (hv 0 1 n01)
  have z₁ := inherit_zero h₁ e₁ (hv 1 2 n12) (v := axis 0)
    (by simp [gap,axis,n01.symm]) (by simp [gap,axis,n01.symm,n20])
  have z₂ := inherit_zero h₁ e₁ (hv 2 0 n20) (v := axis 1)
    (by simp [gap,axis,n01]) (by simp [gap,axis,n01,n12.symm])
  obtain ⟨h₂,e₂⟩ := divide h₁ n12 z₁
  have z₃ := inherit_zero h₂ e₂ z₂ (v := axis 1)
    (by simp [gap,axis,n12.symm]) (by simp [gap,axis,n01,n12.symm])
  obtain ⟨h₃,e₃⟩ := divide h₂ n20 z₃
  refine ⟨h₃,?_⟩
  filter_upwards [e₁,e₂,e₃] with p h₄ h₅ h₆
  rw [h₄,h₅,h₆]
  unfold A gap
  ring

end TriOctagon.D1
