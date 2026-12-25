module
public import TriOctagon.ReceiveStocks

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

/-- A fixed geometry and physical scales, all chosen before the phase. -/
structure Family (L : ℝ) where
  ε : ℝ
  a : ℝ
  c : ℝ
  α : ℝ
  β : ℝ
  g : ℝ
  b : ℝ
  h : Contact L ε a
  hc : 0 < c
  ha : 0 < α
  hb : 0 < β
  hg : 0 < g
  hs : 0 < b

namespace Family
variable (u : Family L)

def r := √(2/(3*u.ε))
def d := √(2/u.ε^3)
def K := LaunchLaw.gain u.g u.b
def target := 100*u.c*u.d/u.r
def η (ν : ℝ) := ν*√(2*u.α)/(u.K*√3*u.r)
def κ (ν : ℝ) := ν/3*(√u.β/u.r)

omit [Fact (0 < L)] in
theorem rp : 0 < u.r := by have := u.h.width; unfold r; positivity

omit [Fact (0 < L)] in
theorem kp : 0 < u.K := by
  have hg := u.hg
  have hs := u.hs
  unfold K LaunchLaw.gain
  positivity

omit [Fact (0 < L)] in
theorem tp : 0 < u.target := by
  have hc := u.hc
  have he := u.h.width
  have hr := u.rp
  unfold target d
  positivity

variable {ν : ℝ}
omit [Fact (0 < L)] in
theorem feasible (hν : u.target ≤ ν) :
    0 < u.η ν ∧ 0 < u.κ ν ∧
    ν^2 = (u.η ν / u.α)^2 * u.r^2 * u.K^2 * (u.α*3) / 2 ∧
    u.κ ν / √u.β * u.r = ν/3 ∧
    u.c*u.d/(u.r*ν) ≤ 1/100 := by
  have ha := u.ha
  have hb := u.hb
  have hr := u.rp
  have hk := u.kp
  have hn := u.tp.trans_le hν
  refine ⟨by unfold η; positivity,by unfold κ; positivity,?_,?_,?_⟩
  · rw [η,div_pow,div_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),
      sq_sqrt (by norm_num)]
    field_simp
  · unfold κ
    field_simp
  · rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hr).mp hν]

/-- For every sufficiently large target and every phase in the interval, the
same gain formulas produce a probe. The initial state alone varies with φ. -/
def prepareProbe (hν : u.target ≤ ν) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 (1/100)) : Probe L where
  p := {
    ε := u.ε, a := u.a, h := u.h, c := u.c, n := u.η ν / u.α, k := u.κ ν / √u.β,
    g := u.g, b := u.b, δ := π/4, x := √u.α • LaunchLaw.coherent φ, hc := u.hc
    hn := div_pos (u.feasible hν).1 u.ha
    hk := div_pos (u.feasible hν).2.1 (sqrt_pos.mpr u.hb) }
  α := u.α
  φ := φ
  ν := ν
  ha := u.ha
  hf := hφ
  hx := rfl
  hy := rfl
  hn := u.tp.trans_le hν
  hr := by
    change ν^2 = (u.η ν/u.α)^2*u.r^2*u.K^2*‖√u.α • LaunchLaw.coherent φ‖^2/2
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt u.ha.le,LaunchLaw.radius]
    exact (u.feasible hν).2.2.1
  hk := (u.feasible hν).2.2.2.1
  hg := (u.feasible hν).2.2.2.2

theorem preparation (hν : u.target ≤ ν) {φ : ℝ} (hφ : φ ∈ Set.Ioc 0 (1/100)) :
    let p := (u.prepareProbe hν hφ).p
    Mild.Trajectory (free u.c)
      (feedback (tents L u.ε u.a) (registration u.g u.b (π/4)) (u.η ν/u.α) (u.κ ν/√u.β))
      (prepare u.α u.β (LaunchLaw.coherent φ) 0 0 0) p.v := by
  intro p
  have he : (prepare u.α u.β (LaunchLaw.coherent φ) 0 0 0 : Sample L) = setCore p.x := by
    simp only [prepare,mix,neg_zero,add_zero,smul_zero]
    rfl
  rw [he]
  exact p.runs

end Family

end TriOctagon.EmptyLaunch
