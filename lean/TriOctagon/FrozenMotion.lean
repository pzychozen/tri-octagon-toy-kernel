module
public import TriOctagon.ResponseProbe

/-! GM01. Solving the stipulated field equations and assigning passive
and inertial masses are separate steps. Here a test body is held out of
the external ensemble. No equation for an evolution of its pose is added. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FrozenTest
open Readouts Stores Decay FieldWork Forces NewtonProof FrozenFields PosedSource

abbrev BodyState := Scalar × Vector × V × V × V

def response (m : ℝ) (x a : V) (Φ : Scalar) (H : Vector) : BodyState :=
  (Φ,H,totalForce m Φ H x a,cross a (H x),
    MassTest.acceleration m (grad Φ x) (magneticForce H x a))

/-- The gradient, moment and acceleration all use the assigned source
mass and dipole. The last equality adopts equality to inertial mass. -/
def laws (G μ : ℝ) (ρ : Scalar) (M : Vector) (m : ℝ) (x a : V)
    (r : BodyState) : Prop :=
  Gravity G ρ r.1 ∧ Magnetic μ M r.2.1 ∧
  probe m r.1 r.2.1 x a r.2.2.1 r.2.2.2.1 ∧ m • r.2.2.2.2 = r.2.2.1

def matter {ι : Type*} (s : Finset ι) (b : ι → Body) (α κ : ℝ) : Scalar :=
  fun x => ∑ i ∈ s, (density (b i) α κ x).1

theorem assigned_pos (a : Body) {α : ℝ} (hα : 0 < α) (κ : ℝ)
    (ha : 0 < a.base ∨ 0 < intensity a.state) : 0 < (assigned a α κ).1 := by
  have h := mass_positive a α κ hα ha
  rwa [(components a α κ).1] at h

theorem fields_and_motion {ι : Type*} (s : Finset ι) (b : ι → Body)
    {α μ : ℝ} (hα : 0 < α) (κ G : ℝ) (hμ : μ ≠ 0) (a : Body)
    (ha : 0 < a.base ∨ 0 < intensity a.state) (r : BodyState) :
    let ρ := matter s b α κ
    let M := BoundCurrent.magnetization s b α κ
    let q := assigned a α κ
    laws G μ ρ M q.1 a.center q.2 r ↔
      r = response q.1 a.center q.2 (phi G ρ) (B (μ/(4*Real.pi)) M) := by
  intro ρ M q
  have hp : 0 < q.1 := assigned_pos a hα κ ha
  rcases r with ⟨Φ,H,F,τ,z⟩
  constructor
  · rintro ⟨hg,hm,hw,hz⟩
    obtain ⟨h₁,h₂⟩ := (ensemble_iff s b α κ G hμ Φ H).mp ⟨hg,hm⟩
    obtain ⟨hf,ht⟩ := (identifies hg hm q.1 a.center q.2 F τ).mp hw
    change q.1 • z = F at hz
    rw [hf] at hz
    have hv := (MassTest.response hp (grad Φ a.center) (magneticForce H a.center q.2) z).mp hz
    rw [hf,ht,hv,h₁,h₂]
    rfl
  · rintro he
    rw [he]
    obtain ⟨hg,hm⟩ := (ensemble_iff s b α κ G hμ (phi G ρ) (B (μ/(4*Real.pi)) M)).mpr ⟨rfl,rfl⟩
    exact ⟨hg,hm,(identifies hg hm _ _ _ _ _).mpr ⟨rfl,rfl⟩,
      (MassTest.response hp _ _ _).mpr rfl⟩

theorem unique_response {ι : Type*} (s : Finset ι) (b : ι → Body)
    {α μ : ℝ} (hα : 0 < α) (κ G : ℝ) (hμ : μ ≠ 0) (a : Body)
    (ha : 0 < a.base ∨ 0 < intensity a.state) :
    ∃! r, laws G μ (matter s b α κ) (BoundCurrent.magnetization s b α κ)
      (assigned a α κ).1 a.center (assigned a α κ).2 r := by
  have e := fields_and_motion s b hα κ G hμ a ha
  exact ⟨_,(e _).mpr rfl,fun r h => (e r).mp h⟩

theorem dot_zero_iff (p : V) : dot p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold dot at h
    ext i
    fin_cases i <;> simp only [Pi.zero_apply,Fin.zero_eta,Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
  · rintro rfl
    simp [dot]

theorem zero_moment (a : Body) {α : ℝ} (hα : 0 < α) (κ : ℝ)
    (hm : (assigned a α κ).1 = 0) : (assigned a α κ).2 = 0 := by
  have hb := MomentLaw.envelope a.rigid κ a.base hα a.state
  change MomentLaw.magnitude (assigned a α κ).2 ≤
    |κ| / α * Real.sqrt (3 / 8) * ((assigned a α κ).1 - a.base) at hb
  have h : MomentLaw.magnitude (assigned a α κ).2 ≤ 0 :=
    hb.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hm.le.trans a.base_nn)))
  apply (dot_zero_iff _).mp
  rw [MomentLaw.magnitude,← not_lt,Real.sqrt_pos,not_lt] at h
  exact h.antisymm (by simp only [dot,← pow_two]; positivity)

theorem zero_inertia {G μ : ℝ} {ρ Φ : Scalar} {M H : Vector}
    (hg : Gravity G ρ Φ) (hm : Magnetic μ M H) (a : Body)
    {α : ℝ} (hα : 0 < α) (κ : ℝ) (hz : (assigned a α κ).1 = 0) (z : V) :
    laws G μ ρ M (assigned a α κ).1 a.center (assigned a α κ).2 (Φ,H,0,0,z) := by
  rw [zero_moment a hα κ hz,hz]
  refine ⟨hg,hm,(identifies hg hm _ _ _ _ _).mpr ?_,zero_smul ℝ _⟩
  simp [totalForce,magneticForce,grad,d,dot,cross,funext_iff]
  intro i
  fin_cases i <;> rfl

theorem fixed_momentum {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (p : V) :
    kinetic n p - kinetic m p = -dot p p*(n-m)/(2*m*n) ∧
    (kinetic n p = kinetic m p ↔ p = 0 ∨ n = m) := by
  have h : kinetic n p - kinetic m p = _ := kinetic_change hm hn p
  refine ⟨h,?_⟩
  rw [← sub_eq_zero,h,div_eq_zero_iff,or_iff_left (by positivity : 2*m*n ≠ 0),
    mul_eq_zero,neg_eq_zero,dot_zero_iff,sub_eq_zero]

theorem native_mass_change {b α : ℝ} (hb : 0 ≤ b) (hα : 0 < α)
    (l : ℝ) {p : V} (hp : p ≠ 0) :
    kinetic (b+α*MassTest.after l) p < kinetic (b+α*MassTest.before) p := by
  have hi : 0 < MassTest.before := by norm_num [MassTest.before,intensity]
  have hm : 0 < b+α*MassTest.before := by positivity
  have he := MassTest.one_step l b α
  have hn : 0 < b+α*MassTest.after l := by linarith
  have hq : 0 < dot p p := lt_of_le_of_ne
    (by simp only [dot,← pow_two]; positivity) (fun h => hp ((dot_zero_iff p).mp h.symm))
  rw [← sub_neg, (fixed_momentum hm hn p).1, he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hq)
    (by positivity)) (by positivity)

/-- A differential check on a proposed motion in fixed external fields.
There is no integration of an orbit here. The attitude cost remains visible. -/
theorem power_test {G μ : ℝ} {ρ Φ : Scalar} {M H : Vector}
    (hg : Gravity G ρ Φ) (hm : Magnetic μ M H) (m : ℝ)
    {q a p : ℝ → V} {ω : V} {t : ℝ}
    (hq : HasDerivAt q (velocity m (p t)) t)
    (ha : HasDerivAt a (cross ω (a t)) t)
    (hp : HasDerivAt p (totalForce m Φ H (q t) (a t)) t) :
    HasDerivAt (fun s => kinetic m (p s) + energy m Φ H (q s) (a s))
      (-dot (cross (a t) (H (q t))) ω) t := by
  convert (kinetic_rate m hp).add (external hg hm m hq ha) using 1
  ring

end TriOctagon.FrozenTest
