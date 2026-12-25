module
public import TriOctagon.TentPort

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

structure Setup (L : ℝ) where
  ε : ℝ
  a : ℝ
  h : Contact L ε a
  c : ℝ
  n : ℝ
  k : ℝ
  g : ℝ
  b : ℝ
  δ : ℝ
  x : Six
  hc : 0 < c
  hn : 0 < n
  hk : 0 < k

def out : Sample L →L[ℝ] Sample L := ContinuousLinearMap.id ℝ (Sample L) -
  (setCore (L:=L) (E:=Six) (F:=Two)).comp (core (L:=L) (E:=Six) (F:=Two))

theorem out_eq (q : Sample L) : out q = q - setCore (core q) := rfl

theorem out_norm (q : Sample L) : ‖out q‖^2 = ‖q‖^2 - ‖core q‖^2 := by
  rw [out_eq,norm_sub_sq_real,work_core,real_inner_self_eq_norm_sq]
  have he (x : Six) : ‖(setCore x : Sample L)‖^2 = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,work_core]
    exact real_inner_self_eq_norm_sq x
  rw [he]
  ring

theorem stock_out (q : Sample L) :
    ‖out q‖^2/2 = carrierStock q + receiverStock q := by
  rw [out_norm]
  have hs := stocks q
  unfold nativeStock at hs
  linarith

theorem jet_core (c : ℝ) (x : Six) : Jet (free c) (setCore x : Sample L) 0 := by
  have he (s : ℝ) : free c s (setCore x : Sample L) = setCore x := by
    change WithLp.toLp 2 (WithLp.toLp 2 (x,0),WithLp.toLp 2
      (move (-c) s 0,move c s 0)) = _
    rw [map_zero,map_zero]; rfl
  unfold Jet
  simp only [he]
  exact hasDerivAt_const _ _

theorem jet_load (c : ℝ) (z : Two) : Jet (free c) (setLoad z : Sample L) 0 := by
  have he (s : ℝ) : free c s (setLoad z : Sample L) = setLoad z := by
    change WithLp.toLp 2 (WithLp.toLp 2 (0,z),WithLp.toLp 2
      (move (-c) s 0,move c s 0)) = _
    rw [map_zero,map_zero]; rfl
  unfold Jet
  simp only [he]
  exact hasDerivAt_const _ _

namespace Setup
variable (p : Setup L)

def B := tents L p.ε p.a
def D := registration p.g p.b p.δ
def R := receiver (E:=Six) p.B p.k
def I : Two →L[ℝ] Sample L := inject.comp p.B
def Y : Sample L →L[ℝ] Two := readPort p.B
def J := feedback p.B p.D p.n p.k
def r := √(2/(3*p.ε))
def d := √(2/p.ε^3)
def W := (ContactPort.generator p.h p.c).choose

omit [Fact (0 < L)] in
theorem rp : 0 < p.r := by have := p.h.width; unfold r; positivity
omit [Fact (0 < L)] in
theorem dp : 0 < p.d := by have := p.h.width; unfold d; positivity
theorem I_jet (z : Two) : Jet (free p.c) (p.I z) (p.W z) ∧ load (p.W z) = 0 ∧
    ‖p.W z‖ ≤ p.c*p.d*‖z‖ := by
  obtain ⟨h1,h2,h3⟩ := (ContactPort.generator p.h p.c).choose_spec z
  refine ⟨h1,h2,?_⟩
  have := p.h.width
  have hc := p.hc
  have hd := p.dp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,d,sq_sqrt (by positivity)]
  exact h3

theorem adj (w : Sample L) (z : Two) : ⟪w,p.I z⟫ = ⟪p.Y w,z⟫ := by
  change ⟪w,inject (p.B z)⟫ = ⟪p.B.adjoint (pressure w),z⟫
  rw [work_inject,adjoint_inner_left]

theorem I_norm (z : Two) : ‖p.I z‖ = p.r * ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg p.rp.le (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq,I,comp_apply,work_inject]
  have ht (u : Field L) : pressure (inject u : Sample L) = u := by
    change mix ((√2)⁻¹ • u) ((√2)⁻¹ • u) = u
    simpa [mix] using mix_left u 0
  have := p.h.width
  rw [ht,real_inner_self_eq_norm_sq,mul_pow,r,sq_sqrt (by positivity)]
  exact mass p.h z

theorem Y_norm (w : Sample L) : ‖p.Y w‖ ≤ p.r * ‖w‖ := by
  by_cases h : p.Y w = 0
  · rw [h,norm_zero]; exact mul_nonneg p.rp.le (norm_nonneg _)
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
  rw [← sq,← real_inner_self_eq_norm_sq,← p.adj]
  apply (real_inner_le_norm _ _).trans_eq
  rw [p.I_norm]
  ring

theorem YI (z : Two) : p.Y (p.I z) = p.r^2 • z := by
  apply ext_inner_right ℝ
  intro u
  rw [← p.adj,real_inner_smul_left]
  have he := norm_add_sq_real (p.I z) (p.I u)
  rw [← map_add,p.I_norm,p.I_norm,p.I_norm,mul_pow,mul_pow,mul_pow,norm_add_sq_real] at he
  linarith

def Run (v : ℝ → Sample L) := Mild.Trajectory (free p.c) p.J (setCore p.x) v

theorem exists_unique : ∃! v, p.Run v := global_exchange _ _ _ _ _ _

variable {p} {v : ℝ → Sample L} (hv : p.Run v)
include hv

theorem strong (t : ℝ) : ∃ u, Jet (free p.c) (v t) u ∧ HasDerivAt v (u + p.J (v t)) t := by
  let d (q : Sample L) := p.W (p.n • p.D (core q) (core q) - p.k • load q)
  have hd (q : Sample L) : Jet (free p.c) (p.J q) (d q) := by
    rw [J,feedback_eq]
    have he := ((jet_core p.c ((-(p.n/2)) • (jac p.D (core q)).adjoint (readPort p.B q))).add
      (jet_load p.c (p.k • readPort p.B q))).add
      (p.I_jet (p.n • p.D (core q) (core q) - p.k • load q)).1
    simp only [zero_add] at he
    exact he
  have hc : Continuous d := by unfold d; fun_prop
  obtain ⟨u,hu⟩ := OrbitSlope.state (free_group _) (port p.B p.D p.n p.k) hv
    (jet_core _ _) hc hd t
  exact ⟨u,hu,OrbitSlope.strong (free_group _) (port p.B p.D p.n p.k) hv t hu⟩

end Setup
end TriOctagon.EmptyLaunch
