module

public import TriOctagon.StripPath

/-! Transfer of the derivative test to convergent native orbits. The chart
distance contracts in the chosen coordinates. The limiting common phase is free. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripLift
open Strip StripGraph StripNewton StripCase Alternating Filter Topology Symmetry
open scoped ComplexConjugate

def read (p : Model) (x : Tri) := basis.symm (BranchChart.proj p.u x)
def decode (p : Model) (w : V) := input p (basis w)
def next (p : Model) (w : V) :=
  basis.symm (BranchChart.q p (BranchChart.q p (basis w)))

variable {p : Model} {z : V} {x : Tri}

theorem read_decode (hu : 0 < p.u 0) (w : V) : read p (decode p w) = w := by
  simp only [read,decode,input,BranchChart.read_slice hu,basis.symm_apply_apply]

theorem decode_read (hu : 0 < p.u 0) (x : Tri) : decode p (read p (gauge p x)) = gauge p x := by
  rw [read,decode,basis.apply_symm_apply]
  apply BranchChart.identify hu
  · exact plane p hu _
  · rw [gauge,anchor_rotate,phase,map_div₀,Complex.conj_ofReal,
      div_mul_eq_mul_div,mul_comm (conj _) _,Complex.mul_conj]
    simp
  · exact BranchChart.read_slice hu _

theorem link (hu : 0 < p.u 0) (w : V) :
    quotient p (quotient p (decode p w)) = decode p (next p w) := by
  have ha (v : V) : quotient p (input p v) = input p (BranchChart.q p v) := by
    simpa only [decode,read,basis.apply_symm_apply,input,BranchChart.q,quotient] using
      (decode_read hu (F p (input p v))).symm
  simp only [decode,next,basis.apply_symm_apply,ha]

theorem smooth (p : Model) (w : V) : DifferentiableAt ℝ (decode p) w := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [decode,input,BranchChart.slice]
  rw [show (fun x : V => (⟨p.u i + (if i = 0 then basis x 0 else
      if i = 1 then basis x 1 else basis x 2),
        BranchChart.basis p.u false i * basis x 3 +
        BranchChart.basis p.u true i * basis x 4⟩ : ℂ)) =
    (fun x => ((p.u i + (if i = 0 then basis x 0 else
      if i = 1 then basis x 1 else basis x 2) : ℝ) : ℂ) +
        ((BranchChart.basis p.u false i * basis x 3 +
        BranchChart.basis p.u true i * basis x 4 : ℝ) : ℂ) * Complex.I) by
          funext x; apply Complex.ext <;> simp]
  split_ifs <;> fun_prop

theorem open_regular (hx : regular p x) : ∀ᶠ y in 𝓝 x, regular p y := by
  unfold regular
  rw [eventually_all]
  intro i
  have ht : Continuous (fun y : Tri => Native.pre p.ε p.g p.k y i) := by
    unfold Native.pre Native.lap
    fun_prop
  exact ht.continuousAt.eventually_ne (hx i)

theorem valid (h : Exchanged p x) :
    ∀ᶠ y in 𝓝 x, regular p y ∧ regular p (F p y) ∧ anchor p (F p y) ≠ 0 ∧
      anchor p (F p (F p y)) ≠ 0 := by
  have hf := (F_diff h.live).continuousAt
  have hg := (F_diff h.other_regular).continuousAt.comp hf
  have ha : Continuous (anchor p) := by unfold anchor; fun_prop
  have hm : anchor p (F p (F p x)) ≠ 0 := by
    obtain ⟨r,hr,he⟩ := h.slice
    rw [h.primitive.1,he]
    positivity
  exact (open_regular h.live).and ((hf.eventually (open_regular h.other_regular)).and
    (((ha.continuousAt.comp hf).eventually_ne h.chart).and ((ha.continuousAt.comp hg).eventually_ne hm)))

theorem control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {j : V →L[ℝ] E} {w : V} {q : ℝ} (h : HasFDerivAt f j w) (hq : ‖j‖ < q) :
    ∀ᶠ y in 𝓝 w, ‖f y - f w‖ ≤ q * ‖y-w‖ := by
  filter_upwards [h.isLittleO.bound (show 0 < q-‖j‖ by linarith)] with y hy
  linarith only [hy,j.le_opNorm (y-w),norm_le_norm_sub_add (f y - f w) (j (y-w))]

theorem local_step (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) :
    ∀ᶠ y in 𝓝 (basis.symm z), ‖next p y - basis.symm z‖ ≤ 9601/10000 * ‖y - basis.symm z‖ := by
  obtain ⟨d,hd,hj⟩ := StripCase.derivative hp hz he
  have hh : HasFDerivAt (BranchChart.q p ∘ BranchChart.q p) (J d)
      (basis (basis.symm z)) := by rw [basis.apply_symm_apply]; exact hd
  have hk : HasFDerivAt (next p) (changed d) (basis.symm z) :=
    basis.symm.hasFDerivAt.comp _ (hh.comp _ basis.hasFDerivAt)
  have ht := control hk hj
  rw [show next p (basis.symm z) = basis.symm z by
    rw [next,basis.apply_symm_apply,he,BranchChart.equivariant,he,involution]] at ht
  exact ht

theorem trap (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) :
    ∃ U δ K, Trap p (input p z) U δ K (9601/10000) ∧
      ∀ᶠ x in 𝓝 (input p z), gauge p x ∈ U := by
  let w := basis.symm z
  have hcy := cycle hp hz he
  have hx : decode p w = input p z := by simp only [decode,w,basis.apply_symm_apply]
  have hs := smooth p w
  let K := ‖fderiv ℝ (decode p) w‖ + 1
  have hk : ‖fderiv ℝ (decode p) w‖ < K := lt_add_one _
  have hv := valid hcy
  rw [← hx] at hv
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp
    ((hs.continuousAt.eventually hv).and
      ((control hs.hasFDerivAt hk).and (local_step hp hz he)))
  let U := decode p '' Metric.ball w r
  let δ := fun y => ‖read p y - w‖
  have hu := host_pos hp 0
  refine ⟨U,δ,K,?_,?_⟩
  · refine ⟨hcy,⟨w,Metric.mem_ball_self hr,hx⟩,?_,?_,?_,?_,?_,?_,by unfold K; positivity,
      ?_,by norm_num⟩
    · rintro _ ⟨v,hv',rfl⟩; exact (hh hv').1.1
    · rintro _ ⟨v,hv',rfl⟩; exact (hh hv').1.2.1
    · rintro _ ⟨v,hv',rfl⟩; exact (hh hv').1.2.2.1
    · rintro _ ⟨v,hv',rfl⟩; exact (hh hv').1.2.2.2
    · rintro _ ⟨v,hv',rfl⟩
      refine ⟨next p v,?_,(link hu v).symm⟩
      have hb : ‖next p v - w‖ ≤ 9601/10000 * ‖v-w‖ := (hh hv').2.2
      rw [Metric.mem_ball,dist_eq_norm] at hv' ⊢
      linarith only [hb,hv',hr]
    · rintro _ ⟨v,hv',rfl⟩
      simp only [← hx,δ,read_decode hu]
      exact (hh hv').2.1
    · rintro _ ⟨v,hv',rfl⟩
      simp only [δ,link hu,read_decode hu]
      exact (hh hv').2.2
  · have ha : anchor p (input p z) ≠ 0 := by
      obtain ⟨a,h₁,h₂⟩ := hcy.slice
      rw [h₂]
      positivity
    have hg : ContinuousAt (gauge p) (input p z) := by
      have ht := (phase_diff ha).continuousAt
      apply continuousAt_pi.mpr
      intro i
      exact (Complex.continuous_conj.continuousAt.comp ht).mul (continuous_apply i).continuousAt
    have hread : Continuous (read p) := by
      unfold read BranchChart.proj BranchChart.dot
      apply basis.symm.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have hm := hread.continuousAt.comp hg
    have ht : read p (gauge p (input p z)) = w := by rw [fixed hcy.slice,← hx,read_decode hu]
    filter_upwards [hm.eventually (Metric.ball_mem_nhds _ hr)] with y hy
    exact ⟨read p (gauge p y),by rw [← ht]; exact hy,decode_read hu y⟩

theorem native_convergence (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) :
    ∀ᶠ y in 𝓝 (input p z), ∃ b : ℂ, ‖b‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p ∘ F p)^[n] y) atTop (𝓝 (rotate b (input p z))) ∧
      Tendsto (fun n : ℕ => F p ((F p ∘ F p)^[n] y)) atTop (𝓝 (rotate b (F p (input p z)))) := by
  obtain ⟨U,δ,K,ht,hm⟩ := trap hp hz he
  have ha : Continuous (anchor p) := by unfold anchor; fun_prop
  have hn : anchor p (input p z) ≠ 0 := by
    obtain ⟨a,h₁,h₂⟩ := ht.cycle.slice
    rw [h₂]
    positivity
  filter_upwards [hm,ha.continuousAt.eventually_ne hn] with y hy h₀
  exact ht.limit (y:=fun n => (F p ∘ F p)^[n] y)
    (fun n => Function.iterate_succ_apply' _ _ _) h₀ hy

/-- The two signs imply positive critical parity for every direction with
negative first and positive second component, as for the selected M2 eigenvector. -/
theorem parity (hz : z ∈ domain) {e₀ e₁ : ℝ} (h₀ : e₀ < 0) (h₁ : 0 < e₁) :
    0 < e₀*z 3 + e₁*z 4 := by
  have hx : z 3 < 0 := neg_pos.mp
    (StripJet.positive_of (ZInterval.negative (chart_in hz 3)) (by decide +kernel))
  have hy := StripJet.positive_of (chart_in hz 4) (by decide +kernel)
  exact add_pos (mul_pos_of_neg_of_neg h₀ hx) (mul_pos h₁ hy)

def Stable (p : Model) (z : V) : Prop :=
  Exchanged p (input p z) ∧
  (∃ d : M, HasFDerivAt (BranchChart.q p ∘ BranchChart.q p) (J d) z ∧
    ‖changed d‖ < 9601/10000) ∧
  ∀ᶠ y in 𝓝 (input p z), ∃ b : ℂ, ‖b‖ = 1 ∧
    Tendsto (fun n : ℕ => (F p ∘ F p)^[n] y) atTop (𝓝 (rotate b (input p z))) ∧
    Tendsto (fun n : ℕ => F p ((F p ∘ F p)^[n] y)) atTop (𝓝 (rotate b (F p (input p z))))

theorem stable (hp : Parameters p) (hz : z ∈ domain) (he : BranchChart.q p z = reflect z) :
    Stable p z :=
  ⟨cycle hp hz he,StripCase.derivative hp hz he,native_convergence hp hz he⟩

/-- Direct existence and stability across the strip, including exact M3 box entry. -/
theorem strip {u : BranchChart.U} {m : ℝ} (h : Seed u m) :
    ∃ f : ℝ → V, ContinuousOn f StripPath.I ∧ StripEndpoint.Up (f (1/200)) ∧
      ∀ t ∈ StripPath.I, f t ∈ domain ∧ BranchChart.q (paper u m t) (f t) = reflect (f t) ∧
        Stable (paper u m t) (f t) := by
  obtain ⟨f,hf,ht,hr⟩ := StripPath.graph h
  exact ⟨f,hf,ht,fun t hμ => ⟨(hr t hμ).1,(hr t hμ).2,
    stable (h.params hμ) (hr t hμ).1 (hr t hμ).2⟩⟩

/-- Apply the bound to any continuous connected branch ending at the inherited
M3 point. There is no assumption that the branch stays in this chart rectangle. -/
theorem connected_strip {u : BranchChart.U} {m : ℝ} (h : Seed u m) {f : ℝ → V}
    (hf : ContinuousOn f StripPath.I)
    (hr : ∀ t ∈ StripPath.I, BranchChart.q (paper u m t) (f t) = reflect (f t))
    (hu : ∀ y, StripEndpoint.Up y → BranchChart.q (paper u m (1/200))
      (BranchChart.q (paper u m (1/200)) y) = y → y = f (1/200))
    {μ : ℝ} (hμ : μ ∈ StripPath.I) : Stable (paper u m μ) (f μ) :=
  stable (h.params hμ) (StripPath.connected h hf hr hu hμ).1 (hr μ hμ)

end TriOctagon.StripLift
