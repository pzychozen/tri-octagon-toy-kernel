module

public import TriOctagon.DrivenDynamics
public import TriOctagon.Bindings
public import TriOctagon.LaunchDebit

/-! # GM03. Switch-off tests for the actual RX/WT exchange stage. -/

@[expose] public section
noncomputable section
namespace TriOctagon.CarrierSwitch
open PeriodicExchange Driven MeasureTheory Filter Topology Set Stores

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {h : ℝ}

/-- A vanished WT port recovers the autonomous path for every input signal. -/
theorem inherited {d : Site E V} (hp : d.P = 0)
    {q : E} {v u : ℝ → E} {b a : Trace h V} (hh : 0 ≤ h)
    (hv : Mild.Trajectory d.U d.J q v) (hu : d.Evolution q b u a) :
    EqOn u v (Icc 0 h) ∧ a = -b := by
  let g (t : ℝ) := d.U (-t) (d.J (v t))
  have hg : Continuous g :=
    d.free.joint.comp (continuous_id.neg.prodMk (d.port.cont.comp hv.1))
  have hw (t : ℝ) : Slab.path q g 0 t = d.U (-t) (v t) :=
    (Mild.rewind d.free hv t).symm
  have he (t : ℝ) : d.U t (Slab.path q g 0 t) = v t := by
    rw [hw,d.free.add,add_neg_cancel,d.free.zero]
  apply d.unique hh hu
  refine ⟨g,⟨hg.intervalIntegrable _ _,?_⟩,fun t _ => (he t).symm,?_⟩
  · intro t ht
    simp [Site.drift,Site.forcing,Site.addIn,hp,he,g]
  · filter_upwards [Lp.coeFn_neg b] with t ht
    simpa only [hp,zero_apply,smul_zero,zero_sub,Pi.neg_apply] using! ht

variable {L : ℝ} [Fact (0 < L)]

theorem off {K : Waves L →ₗᵢ[ℝ] V} {c ε η g scale δ : ℝ}
    {q : Sample L} {u : ℝ → Sample L} {b a : Trace h V}
    (hu : (sending K 0 c ε η g scale δ 0 0).Evolution q b u a)
    {t : ℝ} (ht : t ∈ Icc 0 h) : u t = free c t q := by
  have he := Site.duhamel _ hu ht
  simpa [Site.rhs,sending,feedback_eq] using he

/-- Hybrid split. First take the ordinary successor, then exchange with all
three ports off. Independent receiver and wave data remain arbitrary. -/
theorem mismatch {K : Waves L →ₗᵢ[ℝ] V} {c ε η g scale δ α β S s z W : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {F : Six → Six} {x : Six} (hm : F x ≠ x)
    (hload : s ≠ 1) (hoff : residual 0 S (nextStore 1 s) z W = 0)
    {y : Two} {p r : Field L} {u : ℝ → Sample L} {b a : Trace h V}
    (hu : (sending K 0 c ε η g scale δ 0 0).Evolution
      (prepare α β (F x) y p r) b u a)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    receiverZ β (u t) = y ∧ nativeX α (u t) = F x ∧
      nativeX α (u t) ≠ advance x (F x) z := by
  rw [off hu ht]
  have hq := unpack hα hβ (F x) y p r
  refine ⟨hq.2.1,hq.1,?_⟩
  change nativeX α (prepare α β (F x) y p r) ≠ _
  rw [hq.1]
  apply Ne.symm
  apply Accounting.uncoupled hm
  rw [(Switch.doubling hoff).1]
  exact fun e => hload (by linarith)

/-- Only the added port is off. For an empty start with nonzero
registered drive, the inherited near receiver gains energy immediately. -/
theorem older_active {K : Waves L →ₗᵢ[ℝ] V} (p : EmptyLaunch.Setup L)
    (hf : 0 < ‖p.F 0‖) (hh : 0 < h)
    {u : ℝ → Sample L} {b a : Trace h V}
    (hu : (sending K 0 p.c p.ε p.a p.g p.b p.δ p.n p.k).Evolution
      (setCore p.x) b u a) :
    a = -b ∧ EqOn u p.v (Icc 0 h) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < debit p.B p.D p.n (u t) ∧ 0 < receiverStock (u t) := by
  let d := sending K 0 p.c p.ε p.a p.g p.b p.δ p.n p.k
  have hp : d.P = 0 := by simp [d,sending]
  have hv : Mild.Trajectory d.U d.J (setCore p.x) p.v := p.runs
  obtain ⟨he,ha⟩ := inherited (d:=d) hp hh.le hv hu
  refine ⟨ha,he,?_⟩
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t < h := (gt_mem_nhds hh).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht,self_mem_nhdsWithin,p.early hf] with t h₁ h₂ h₃
  rw [he (show t ∈ Icc (0:ℝ) h from ⟨le_of_lt h₂,h₁.le⟩)]
  exact ⟨h₃.1,h₃.2.1⟩

def fitted (S β z : ℝ) : Two := WithLp.toLp 2 (Real.sqrt S / Real.sqrt β * z,0)

/-- One can force the numerical storage to agree at every gain by a new
preparation. This embedding is a comparison, not an inherited interface. -/
theorem fitted_stock {S β : ℝ} (hS : 0 < S) (hβ : 0 < β) (α z : ℝ)
    (x : Six) (p r : Field L) :
    receiverStock (prepare α β x (fitted S β z) p r) = store S z := by
  change ‖Real.sqrt β • fitted S β z‖^2 / 2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hβ.le,
    WithLp.prod_norm_sq_eq_of_L2]
  change β * (‖Real.sqrt S / Real.sqrt β * z‖^2 + ‖(0:ℝ)‖^2) / 2 = _
  rw [norm_zero,Real.norm_eq_abs,sq_abs,mul_pow,div_pow,
    Real.sq_sqrt hS.le,Real.sq_sqrt hβ.le,store]
  field_simp
  ring

/-- The fitted preparation even leaves the desired energy in place.
Still, after switch-off, the hybrid misses the scalar advance. -/
theorem fitted_mismatch {K : Waves L →ₗᵢ[ℝ] V} {c ε η g scale δ α β S s z W : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S) {F : Six → Six} {x : Six} (hm : F x ≠ x)
    (hload : s ≠ 1) (hoff : residual 0 S (nextStore 1 s) z W = 0)
    {p r : Field L} {u : ℝ → Sample L} {b a : Trace h V}
    (hu : (sending K 0 c ε η g scale δ 0 0).Evolution
      (prepare α β (F x) (fitted S β (nextStore 1 s)) p r) b u a)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    receiverStock (u t) = store S (nextStore 1 s) ∧
      nativeX α (u t) ≠ advance x (F x) z := by
  refine ⟨?_,(mismatch hα hβ hm hload hoff hu ht).2.2⟩
  rw [off hu ht]
  exact fitted_stock hS hβ α (nextStore 1 s) (F x) p r

end TriOctagon.CarrierSwitch
