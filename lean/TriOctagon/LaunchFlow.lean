module
public import TriOctagon.ExchangeSlope

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Setup
variable (p : Setup L)

def v := p.exists_unique.exists.choose
theorem runs : p.Run p.v := p.exists_unique.exists.choose_spec
theorem initial : p.v 0 = setCore p.x := by
  simpa only [intervalIntegral.integral_same,add_zero,(free_group p.c).zero] using p.runs.2 0

def X (s : ℝ) := core (p.v s)
def U (s : ℝ) := out (p.v s)
def F (s : ℝ) := p.D (p.X s) (p.X s)
def A (q : Sample L) := deriv (fun s => free p.c s q) 0 + p.R q
def LinearAt (q j : Sample L) := Jet (free p.c) q (j - p.R q)

theorem start : p.U 0 = 0 := by rw [U,initial,out_eq]; exact sub_self _

theorem ball (s : ℝ) : ‖p.X s‖ ≤ ‖p.x‖ := by
  have he := out_norm (p.v s)
  rw [Mild.conserved (free_group _) (port p.B p.D p.n p.k) p.runs s,
    ← real_inner_self_eq_norm_sq (setCore p.x : Sample L),work_core] at he
  change ‖p.U s‖^2 = ⟪p.x,p.x⟫ - ‖p.X s‖^2 at he
  rw [real_inner_self_eq_norm_sq] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖p.U s‖])

theorem matchY (q : Sample L) : p.Y (out q) = p.Y q := by
  rw [out_eq,map_sub]
  have hz : pressure (setCore (F:=Two) (core q) : Sample L) = 0 := by
    change (√2)⁻¹ • ((0 : Field L) + 0) = 0
    simp
  change p.Y q - p.B.adjoint (pressure (setCore (F:=Two) (core q) : Sample L)) = _
  rw [hz,map_zero,sub_zero]

theorem skew {q j : Sample L} (h : p.LinearAt q j) : ⟪q,j⟫ = 0 := by
  have hs := Jet.skew h (free_group _)
  rw [inner_sub_right,R,receiver_work,sub_zero] at hs
  exact hs

theorem scaled {q j : Sample L} (h : p.LinearAt q j) (u : ℝ) :
    p.LinearAt (u • q) (u • j) := by
  unfold LinearAt at *
  rw [map_smul,← smul_sub]
  exact h.scale u

theorem diff_lin {q j w z : Sample L} (h : p.LinearAt q j) (hw : p.LinearAt w z) :
    p.LinearAt (q-w) (j-z) := by
  unfold LinearAt at *
  rw [map_sub,show j-z-(p.R q-p.R w)=j-p.R q-(z-p.R w) by abel]
  exact h.sub hw

theorem injection (z : Two) :
    p.LinearAt (p.I z) (p.W z + p.k • setLoad (p.r^2 • z)) := by
  have he : p.R (p.I z) = p.k • setLoad (p.r^2 • z) := by
    rw [R,receiver_eq,← p.YI]
    have hz : load (p.I z) = 0 := rfl
    rw [hz,map_zero,map_zero,sub_zero]; rfl
  rw [LinearAt,he,add_sub_cancel_right]
  exact (p.I_jet z).1

theorem load_lin (z : Two) : p.LinearAt (setLoad z) (-(p.k • p.I z)) := by
  have hz : pressure (setLoad z : Sample L) = 0 := by
    change (√2)⁻¹ • ((0 : Field L) + 0) = 0
    simp
  have hY : readPort p.B (setLoad z : Sample L) = 0 := by
    rw [readPort,comp_apply,hz,map_zero]
  rw [LinearAt,R,receiver_eq,hY,map_zero,zero_sub,smul_neg]
  change Jet _ _ (-(p.k • p.I z) - -(p.k • p.I z))
  rw [sub_self]
  exact jet_load _ _

theorem actual (t : ℝ) : p.LinearAt (p.U t) (p.A (p.U t)) ∧
    HasDerivAt p.U (p.A (p.U t) + p.n • p.I (p.F t)) t := by
  obtain ⟨u,hu,hv⟩ := strong p.runs t
  have hq : Jet (free p.c) (p.U t) u := by
    rw [U,out_eq]
    simpa only [sub_zero] using hu.sub (jet_core p.c (core (p.v t)))
  have hc : core u = 0 := by
    unfold Jet at hu
    have ht := (core (L:=L) (E:=Six) (F:=Two)).hasFDerivAt.comp_hasDerivAt 0 hu
    change HasDerivAt (fun _ => core (p.v t)) (core u) 0 at ht
    exact ht.unique (hasDerivAt_const _ _)
  have he : p.A (p.U t) = u + p.R (p.U t) := by
    unfold Jet at hq
    rw [A,hq.deriv]
  rw [he]
  refine ⟨by rw [LinearAt,add_sub_cancel_right]; exact hq,?_⟩
  have ho := (out (L:=L)).hasFDerivAt.comp_hasDerivAt t hv
  change HasDerivAt p.U _ t at ho
  convert ho using 1
  have hy : readPort p.B (p.U t) = p.Y (p.v t) := p.matchY _
  have hl : load (p.U t) = load (p.v t) := by
    rw [U,out_eq,map_sub,show load (setCore (core (p.v t)) : Sample L) = 0 by rfl,sub_zero]
  have ec (x : Six) : out (setCore x : Sample L) = 0 := sub_self _
  have el (z : Two) : out (setLoad z : Sample L) = setLoad z := by
    rw [out_eq,show core (setLoad z : Sample L) = 0 by rfl,map_zero,sub_zero]
  have ei (x : Field L) : out (inject x : Sample L) = inject x := by
    rw [out_eq,show core (inject x : Sample L) = 0 by rfl,map_zero,sub_zero]
  have eu : out u = u := by rw [out_eq,hc,map_zero,sub_zero]
  rw [R,receiver_eq,hy,hl,J,feedback_eq,map_add,eu,map_add,map_add,ec,el,ei]
  simp only [F,X,I,Y,comp_apply,map_sub,map_smul,smul_sub]
  abel

theorem native (t : ℝ) : HasDerivAt p.X
    ((-(p.n/2)) • (jac p.D (p.X t)).adjoint (p.Y (p.U t))) t := by
  have ht := site_deriv p.runs core (fun _ _ => rfl) t
  rw [feedback_eq,map_add,map_add] at ht
  rw [U,matchY]
  simpa only [add_zero] using (show HasDerivAt p.X
    ((-(p.n/2)) • (jac p.D (p.X t)).adjoint (p.Y (p.v t)) + (0:Six) + 0) t from ht)

theorem regular : Differentiable ℝ p.F :=
  fun t => ((drive_deriv p.D _).comp_hasDerivAt t (p.native t)).differentiableAt

theorem drift (t : ℝ) : ‖deriv p.F t‖ ≤ p.n/2 * (LaunchLaw.gain p.g p.b)^2 *
    ‖p.x‖^2 * ‖p.Y (p.U t)‖ := by
  unfold F D
  simpa only [mul_one] using LaunchControl.actual (x:=p.X) (t:=t) (α:=1) (η:=p.n)
    (κ:=p.g) (σ:=p.b) (δ:=p.δ) (p.Y (p.U t))
    (by simpa [LaunchControl.kick,D] using p.native t) p.hn.le zero_lt_one (p.ball t)

end Setup
end TriOctagon.EmptyLaunch
