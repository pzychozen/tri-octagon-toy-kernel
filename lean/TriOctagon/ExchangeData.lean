module

public import TriOctagon.ExchangePorts

/-! The fixed-geometry instance of the exchange model. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PeriodicExchange
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace

abbrev Six := EuclideanSpace ℝ (Fin 6)
abbrev Two := Pair ℝ ℝ
abbrev Sample (L : ℝ) [Fact (0 < L)] := State L Six Two

variable {L : ℝ} [Fact (0 < L)]

/-- Tents use intrinsic circle distance, so straddling the origin is harmless. -/
def tent (ε : ℝ) (s : AddCircle L) : C(AddCircle L, ℝ) :=
  ⟨fun t => ε⁻¹ * max (1 - dist t s / ε) 0, by fun_prop⟩

def profile (ε : ℝ) (s : AddCircle L) : Field L :=
  ContinuousMap.toLp 2 volume ℝ (tent ε s)

def spread (a b : Field L) : Two →L[ℝ] Field L :=
  (WithLp.fstL 2 ℝ ℝ ℝ).smulRight a + (WithLp.sndL 2 ℝ ℝ ℝ).smulRight b

theorem spread_ae (a b : Field L) (v : Two) :
    ∀ᵐ s : AddCircle L, spread a b v s = v.fst * a s + v.snd * b s := by
  change ∀ᵐ s : AddCircle L, (v.fst • a + v.snd • b) s = _
  filter_upwards [Lp.coeFn_add (v.fst • a) (v.snd • b),
    Lp.coeFn_smul v.fst a,Lp.coeFn_smul v.snd b] with s hs ha hb
  rw [hs,Pi.add_apply,ha,hb]; rfl

theorem spread_adjoint (a b p : Field L) :
    (spread a b).adjoint p = WithLp.toLp 2
      (∫ s, a s * p s, ∫ s, b s * p s) := by
  let e : Two := WithLp.toLp 2 (1,0)
  let f : Two := WithLp.toLp 2 (0,1)
  have he : spread a b e = a := by change (1:ℝ) • a + (0:ℝ) • b = _; simp
  have hf : spread a b f = b := by change (0:ℝ) • a + (1:ℝ) • b = _; simp
  have ha := (spread a b).adjoint_inner_right e p
  have hb := (spread a b).adjoint_inner_right f p
  rw [he,L2.inner_def] at ha
  rw [hf,L2.inner_def] at hb
  simp only [e,f,WithLp.prod_inner_apply,Real.inner_apply,
    one_mul,zero_mul,add_zero,zero_add] at ha hb
  exact congrArg (WithLp.toLp 2) (Prod.ext ha hb)

def tents (L : ℝ) [Fact (0 < L)] (ε η : ℝ) : Two →L[ℝ] Field L :=
  spread (profile ε ((L/2 - η : ℝ) : AddCircle L))
         (profile ε ((L/2 + η : ℝ) : AddCircle L))

theorem tent_reading (ε η : ℝ) (p : Field L) :
    (tents L ε η).adjoint p = WithLp.toLp 2
      (∫ s, tent ε ((L/2 - η : ℝ) : AddCircle L) s * p s,
       ∫ s, tent ε ((L/2 + η : ℝ) : AddCircle L) s * p s) := by
  rw [tents,spread_adjoint]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume
      (tent ε ((L/2 - η : ℝ) : AddCircle L))).mul (EventuallyEq.rfl (f:=fun s => p s)))
  · exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume
      (tent ε ((L/2 + η : ℝ) : AddCircle L))).mul (EventuallyEq.rfl (f:=fun s => p s)))

def coord (i j : Fin 6) : Six →L[ℝ] Six →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj i) (EuclideanSpace.proj j)

/-- Three columns of K applied to a × b, with the six slots (a,b). -/
def chiral (u v w : Two) : Six →L[ℝ] Six →L[ℝ] Two :=
  post ((ContinuousLinearMap.id ℝ ℝ).smulRight u) (coord 1 5 - coord 2 4) +
  post ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (coord 2 3 - coord 0 5) +
  post ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (coord 0 4 - coord 1 3)

theorem chiral_value (u v w : Two) (x : Six) :
    chiral u v w x x = (x 1 * x 5 - x 2 * x 4) • u +
      (x 2 * x 3 - x 0 * x 5) • v + (x 0 * x 4 - x 1 * x 3) • w := rfl

def registration (κ scale δ : ℝ) :=
  let a := κ * scale / Real.sqrt 7
  let d := (WithLp.toLp 2 ((1:ℝ),(1:ℝ)) : Two)
  let e := (WithLp.toLp 2 ((1:ℝ),(-1:ℝ)) : Two)
  chiral ((2*a*Real.sin δ) • d) ((2*a*Real.cos δ) • d) ((a*Real.sqrt 3) • e)

/-- No regularity of the preparation is required beyond square integrability.
In energy coordinates the two gains are ηN / αN and ηR / √βR. -/
theorem circle_exchange (c ε η κ scale δ ηN αN ηR βR : ℝ) (q : Sample L) :
    ∃! v, Mild.Trajectory (free c)
      (feedback (tents L ε η) (registration κ scale δ) (ηN / αN) (ηR / Real.sqrt βR)) q v :=
  global_exchange _ _ _ _ _ _

end TriOctagon.PeriodicExchange
