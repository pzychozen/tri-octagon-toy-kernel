module
public import TriOctagon.RegisteredSwitch

/-! GM03 §6. A single preparation with actual exchange trajectories,
the calibrated receiver stock, normalized observer and registered channels. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CarrierSwitch
open Readouts PeriodicExchange Driven Stores FourierBox Set

variable {L : ℝ} [Fact (0 < L)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def Experiment (K : Waves L →ₗᵢ[ℝ] V) (α β S s : ℝ) {h : ℝ}
    (c ε η g scale δ l : ℝ) (p r : Field L) (b : Trace h V) : Prop :=
    let q := path s
    let y := Direction.control s l
    let H := nextStore 1 s
    let x := advance q y H
    let d := sending K 0 c ε η g scale δ 0 0
    let init := prepare α β (slots y) (fitted S β H) p r
    Switch.Matches q x y s ∧
    (∀ w : ℝ, Stores.residual 0 S H H w = 0 ∧ nextStore H H = H) ∧
    (∀ v : ℂ, ‖v‖ = 1 → ¬ Bearings.Admitted (fun i => v * q i) ∧
      3/625 < H - Lens.advance H (fun i => v * q i)) ∧
    ∃ u a, d.Evolution init b u a ∧ ∀ t ∈ Icc 0 h,
      receiverStock (u t) = store S H ∧ receiverZ β (u t) = fitted S β H ∧
      fromSlots (nativeX α (u t)) = y ∧
      ∀ i : ZMod 3, 5561/125000000 < ‖x i - fromSlots (nativeX α (u t)) i‖

theorem comparison (K : Waves L →ₗᵢ[ℝ] V) {α β S s h : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S) (hs : registered s) (hh : 0 ≤ h)
    (c ε η g scale δ l : ℝ) (p r : Field L) (b : Trace h V) :
    Experiment K α β S s c ε η g scale δ l p r b := by
  unfold Experiment
  intro q y H x d init
  have he (w : ℝ) : Stores.residual 0 S H H w = 0 := (nonneutral _ _ _ _).mpr rfl
  have hp := (Switch.persistent (he 0)).2
  have fresh : Stores.residual 0 S 1 1 0 = 0 := (nonneutral _ _ _ _).mpr rfl
  obtain ⟨hy,hx⟩ := Switch.matched q y (he 0) fresh
  rw [hy] at hx
  obtain ⟨u,a,hu⟩ := d.exists_evolution hh init b
  refine ⟨hx,fun w => ⟨he w,hp⟩,fun v hv => ⟨FourierDomain.path _ _,?_⟩,
    u,a,hu,fun t ht => ?_⟩
  · have hd := ema_gap hs (he 0) hv
    rw [hp] at hd
    exact hd
  · have hne : s ≠ 1 := by
      have hb := (away hs).2
      rintro rfl
      norm_num at hb
    obtain ⟨hr,hn,_⟩ := fourier_trial (s:=s) (l:=l) hα hβ hS hs.1 hne (he 0) hu ht
    obtain ⟨hz,hg⟩ := receiver_gap (l:=l) hα hβ hs (he 0) hu ht
    exact ⟨hr,hz,by rw [hn,slots_inverse],hg⟩


theorem all_registered (K : Waves L →ₗᵢ[ℝ] V) {α β S h : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S) (hh : 0 ≤ h)
    (c ε η g scale δ l : ℝ) (p r : Field L) (b : Trace h V)
    (pose : Benchmark.Pose) {distance : ℝ} (hd : distance ∈ ({1,2} : Set ℝ)) :
    ∃! s, registered s ∧
      FourierBox.residual (Benchmark.data pose distance) s s = 0 ∧
      Experiment K α β S s c ε η g scale δ l p r b := by
  obtain ⟨s,⟨hs,hr⟩,hu⟩ := witnesses pose distance hd
  exact ⟨s,⟨hs,hr,comparison K hα hβ hS hs hh c ε η g scale δ l p r b⟩,
    fun t ht => hu t ⟨ht.1,ht.2.1⟩⟩

end TriOctagon.CarrierSwitch
