module

public import TriOctagon.PeriodicExchange

/-! Reciprocal exchange, in energy coordinates. The carrier is the pair of
real travelling fields on a circle with arclength measure. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PeriodicExchange
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace NNReal

open ContinuousLinearMap
variable {L : ℝ} [Fact (0 < L)]
variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]


def combine (f : E →L[ℝ] F) (g : E →L[ℝ] G) : E →L[ℝ] Pair F G :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap.comp (f.prod g)

def post (f : G →L[ℝ] H) (d : E →L[ℝ] F →L[ℝ] G) : E →L[ℝ] F →L[ℝ] H :=
  ((compL ℝ F G H) f).comp d

def core : State L E F →L[ℝ] E := (WithLp.fstL 2 ℝ E F).comp (WithLp.fstL 2 ℝ _ _)
def load : State L E F →L[ℝ] F := (WithLp.sndL 2 ℝ E F).comp (WithLp.fstL 2 ℝ _ _)
def pressure : State L E F →L[ℝ] Field L :=
  (Real.sqrt 2)⁻¹ • ((WithLp.fstL 2 ℝ (Field L) (Field L) + WithLp.sndL 2 ℝ (Field L) (Field L)).comp (WithLp.sndL 2 ℝ _ _))

def setCore : E →L[ℝ] State L E F :=
  combine (combine (ContinuousLinearMap.id ℝ E) 0) 0
def setLoad : F →L[ℝ] State L E F :=
  combine (combine 0 (ContinuousLinearMap.id ℝ F)) 0
def inject : Field L →L[ℝ] State L E F :=
  let k := (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ (Field L))
  combine 0 (combine k k)

theorem work_core (q : State L E F) (x : E) : ⟪q, setCore x⟫ = ⟪core q,x⟫ := by
  change ⟪q.fst.fst,x⟫ + ⟪q.fst.snd, (0 : F)⟫ + ⟪q.snd,0⟫ = ⟪q.fst.fst,x⟫
  simp

theorem work_load (q : State L E F) (z : F) : ⟪q, setLoad z⟫ = ⟪load q,z⟫ := by
  change ⟪q.fst.fst,(0 : E)⟫ + ⟪q.fst.snd,z⟫ + ⟪q.snd,0⟫ = ⟪q.fst.snd,z⟫
  simp

theorem work_inject (q : State L E F) (p : Field L) : ⟪q, inject p⟫ = ⟪pressure q,p⟫ := by
  change ⟪q.fst,0⟫ + (⟪q.snd.fst,(Real.sqrt 2)⁻¹ • p⟫ + ⟪q.snd.snd,(Real.sqrt 2)⁻¹ • p⟫) =
    ⟪(Real.sqrt 2)⁻¹ • (q.snd.fst+q.snd.snd),p⟫
  rw [inner_zero_right,zero_add,real_inner_smul_left,inner_add_left,mul_add,
    real_inner_smul_right,real_inner_smul_right]

variable [CompleteSpace E] [CompleteSpace F]
variable (B : F →L[ℝ] Field L) (D : E →L[ℝ] E →L[ℝ] F) (n m : ℝ)


def readPort : State L E F →L[ℝ] F := B.adjoint.comp pressure

def jac := D + D.flip

omit [CompleteSpace E] [CompleteSpace F] in
theorem drive_deriv (x : E) : HasFDerivAt (fun y => D y y) (jac D x) x :=
  D.hasFDerivAt.clm_apply (hasFDerivAt_id x)

def transpose : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E := adjoint.toContinuousLinearEquiv.toContinuousLinearMap

def receiver : State L E F →L[ℝ] State L E F :=
  m • ((setLoad (L:=L) (E:=E)).comp (readPort B (E:=E)) -
     (inject (L:=L) (E:=E) (F:=F)).comp (B.comp (load (L:=L) (E:=E))))

def source : State L E F →L[ℝ] State L E F →L[ℝ] State L E F :=
  n • post ((inject (L:=L) (E:=E) (F:=F)).comp B) (D.bilinearComp (core (L:=L) (F:=F)) core) -
    (n/2) • post (setCore (L:=L) (F:=F))
      ((transpose.comp (jac D)).bilinearComp (core (L:=L) (F:=F)) (readPort B (E:=E)))

omit [CompleteSpace E] in
theorem receiver_eq (q : State L E F) :
    receiver B m q = m • (setLoad (readPort B q) - inject (B (load q))) := rfl

theorem source_eq (q : State L E F) :
    source B D n q q = n • inject (B (D (core q) (core q))) -
      (n/2) • setCore ((jac D (core q)).adjoint (readPort B q)) := rfl

omit [CompleteSpace E] in
theorem receiver_work (q : State L E F) : ⟪q, receiver B m q⟫ = 0 := by
  rw [receiver_eq,real_inner_smul_right,inner_sub_right,work_load,work_inject]
  change m * (⟪load q, B.adjoint (pressure q)⟫ - _) = _
  rw [adjoint_inner_right,real_inner_comm,sub_self,mul_zero]

theorem source_work (q : State L E F) : ⟪q, source B D n q q⟫ = 0 := by
  rw [source_eq,inner_sub_right,real_inner_smul_right,real_inner_smul_right,work_inject,
    work_core,adjoint_inner_right,jac,add_apply,add_apply,flip_apply,inner_add_left]
  simp only [readPort,comp_apply,adjoint_inner_right]
  rw [real_inner_comm (pressure q)]
  ring

/-- In energy coordinates the right hand side excluding free transport. -/
def feedback := Mild.powerPort (receiver B m) (source B D n)

theorem port : Mild.Port (feedback B D n m) :=
  Mild.skew_port _ _ (receiver_work B m) (source_work B D n)

theorem feedback_eq (q : State L E F) :
    feedback B D n m q =
      setCore ((-(n/2)) • (jac D (core q)).adjoint (readPort B q)) +
      setLoad (m • readPort B q) +
      inject (B (n • D (core q) (core q) - m • load q)) := by
  simp only [feedback,Mild.powerPort,receiver_eq,source_eq,map_sub,map_smul,smul_sub,neg_smul,map_neg]
  abel

theorem global_exchange (c : ℝ) (q : State L E F) :
    ∃! v, Mild.Trajectory (free c) (feedback B D n m) q v :=
  Mild.existence (free_group c) (port B D n m) q

end TriOctagon.PeriodicExchange
