module

public import TriOctagon.ExchangeData

/-! Physical coordinates, energy norm and feedback in the native variables. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PeriodicExchange
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace NNReal
variable {L : ℝ} [Fact (0 < L)]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]


def mix (p r : E) := (Real.sqrt 2)⁻¹ • (p+r)

theorem mix_left (p r : E) : mix (mix p r) (mix p (-r)) = p := by
  simp only [mix,← smul_add,smul_smul]
  rw [show (p+r)+(p+-r) = (2:ℝ) • p by rw [two_smul]; abel,smul_smul,
    ← mul_inv,← sq,Real.sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem mix_right (p r : E) : mix (mix p r) (-mix p (-r)) = r := by
  simp only [mix,← smul_neg,← smul_add,smul_smul]
  rw [show (p+r)+-(p+-r) = (2:ℝ) • r by rw [two_smul]; abel,smul_smul,
    ← mul_inv,← sq,Real.sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem mix_sq (p r : E) : ‖mix p r‖^2 + ‖mix p (-r)‖^2 = ‖p‖^2 + ‖r‖^2 := by
  simp only [mix,← sub_eq_add_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),norm_add_sq_real,norm_sub_sq_real]
  ring

def prepare (α β : ℝ) (x : E) (z : F) (p r : Field L) : State L E F :=
  WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt α • x,Real.sqrt β • z),
    WithLp.toLp 2 (mix p r,mix p (-r)))

def nativeX (α : ℝ) (q : State L E F) := (Real.sqrt α)⁻¹ • core q
def receiverZ (β : ℝ) (q : State L E F) := (Real.sqrt β)⁻¹ • load q
def flux (q : State L E F) := mix q.snd.fst (-q.snd.snd)

theorem unpack {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (x : E) (z : F) (p r : Field L) :
    nativeX α (prepare α β x z p r) = x ∧ receiverZ β (prepare α β x z p r) = z ∧
    pressure (prepare α β x z p r) = p ∧ flux (prepare α β x z p r) = r :=
  ⟨inv_smul_smul₀ (Real.sqrt_pos.2 ha).ne' x,inv_smul_smul₀ (Real.sqrt_pos.2 hb).ne' z,
    mix_left p r,mix_right p r⟩

theorem repack {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (q : State L E F) :
    prepare α β (nativeX α q) (receiverZ β q) (pressure q) (flux q) = q := by
  change WithLp.toLp 2 (WithLp.toLp 2 (Real.sqrt α • (Real.sqrt α)⁻¹ • q.fst.fst,
    Real.sqrt β • (Real.sqrt β)⁻¹ • q.fst.snd),WithLp.toLp 2
    (mix (mix q.snd.fst q.snd.snd) (mix q.snd.fst (-q.snd.snd)),
     mix (mix q.snd.fst q.snd.snd) (-mix q.snd.fst (-q.snd.snd)))) = q
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 ha).ne',smul_inv_smul₀ (Real.sqrt_pos.2 hb).ne',
    mix_left,mix_right]
  rfl

theorem prepared_norm {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (x : E) (z : F) (p r : Field L) :
    ‖prepare α β x z p r‖^2 = α*‖x‖^2 + β*‖z‖^2 + (‖p‖^2 + ‖r‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt α • x‖^2 + ‖Real.sqrt β • z‖^2 + (‖mix p r‖^2 + ‖mix p (-r)‖^2) = _
  rw [mix_sq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]

def storage (α β : ℝ) (q : State L E F) :=
  (α*‖nativeX α q‖^2 + β*‖receiverZ β q‖^2 + (‖pressure q‖^2 + ‖flux q‖^2)) / 2

theorem storage_eq {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (q : State L E F) :
    storage α β q = ‖q‖^2 / 2 := by
  unfold storage
  rw [← prepared_norm ha hb,repack ha hb]

/-- The two-sided mild exchange with the original trial storage. -/
theorem matched_storage {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (c ε η κ scale δ ηN ηR : ℝ) (q : Sample L) :
    ∃! v, Mild.Trajectory (free c)
      (feedback (tents L ε η) (registration κ scale δ) (ηN / α) (ηR / Real.sqrt β)) q v ∧
      ∀ t, storage α β (v t) = storage α β q := by
  obtain ⟨v,hv,hu⟩ := circle_exchange c ε η κ scale δ ηN α ηR β q
  refine ⟨v,⟨hv,fun t => ?_⟩,fun w hw => hu w hw.1⟩
  rw [storage_eq ha hb,storage_eq ha hb,Mild.conserved (free_group c) (port _ _ _ _) hv t]

variable [CompleteSpace E] [CompleteSpace F]

/-- The non-transport right hand side in the paper's physical coordinates.
The forcing of r is zero. The second component is the collocated receiver. -/
theorem prepared_feedback {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (B : F →L[ℝ] Field L) (D : E →L[ℝ] E →L[ℝ] F) (ηN ηR : ℝ)
    (x : E) (z : F) (p r : Field L) :
    feedback B D (ηN / α) (ηR / Real.sqrt β) (prepare α β x z p r) =
    prepare α β ((-(ηN/(2*α))) • (jac D x).adjoint (B.adjoint p))
      ((ηR/β) • B.adjoint p) (B (ηN • D x x - ηR • z)) 0 := by
  have ht : readPort B (prepare α β x z p r) = B.adjoint p :=
    congrArg B.adjoint (unpack ha hb x z p r).2.2.1
  have hx : core (prepare α β x z p r) = Real.sqrt α • x := rfl
  have hz : load (prepare α β x z p r) = Real.sqrt β • z := rfl
  have ha' := Real.sq_sqrt ha.le
  have hb' := Real.sq_sqrt hb.le
  have hbp := Real.sqrt_pos.2 hb
  have hc : ηN / α * (Real.sqrt α * Real.sqrt α) = ηN := by
    rw [← sq,ha',div_mul_cancel₀ _ ha.ne']
  have hr : ηR / Real.sqrt β * Real.sqrt β = ηR :=
    div_mul_cancel₀ _ hbp.ne'
  have hr' : ηR / Real.sqrt β = Real.sqrt β * (ηR / β) := by
    field_simp
    nlinarith [congrArg (fun z => ηR*z) hb']
  have hn : -(ηN/α/2)*Real.sqrt α = Real.sqrt α * -(ηN/(2*α)) := by ring
  rw [feedback_eq,ht,hx,hz]
  simp only [map_smul,smul_apply,smul_smul]
  rw [hc,hr,hr',hn]
  generalize (jac D x).adjoint (B.adjoint p) = u
  generalize B.adjoint p = v
  generalize B (ηN • D x x - ηR • z) = w
  rw [← map_smul,← map_smul]
  let a := (Real.sqrt α * -(ηN/(2*α))) • u
  let b := (Real.sqrt β * (ηR/β)) • v
  let h := (Real.sqrt 2)⁻¹ • w
  change WithLp.toLp 2 (WithLp.toLp 2 ((a+0)+0, (0+b)+0),
      WithLp.toLp 2 ((0+0)+h,(0+0)+h)) = _
  simp [prepare,mix,smul_smul,a,b,h]

end TriOctagon.PeriodicExchange
