module

public import TriOctagon.SkewPort
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Reciprocal exchange, in energy coordinates. The carrier is the pair of
real travelling fields on a circle with arclength measure. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PeriodicExchange
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace NNReal


abbrev Field (L : ℝ) [Fact (0 < L)] := Lp ℝ 2 (volume : Measure (AddCircle L))

variable {L : ℝ} [Fact (0 < L)]

/-- Pull back by the spatial translation through `a`. -/
def slide (a : ℝ) : Field L →ₗᵢ[ℝ] Field L :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume (a : AddCircle L))

theorem slide_ae (a : ℝ) (u : Field L) :
    ∀ᵐ x : AddCircle L, slide a u x = u (x + (a : AddCircle L)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (a : AddCircle L))

theorem slide_add (a b : ℝ) (u : Field L) :
    slide a (slide b u) = slide (a + b) u := by
  have e : (fun x => x + (b : AddCircle L)) ∘ (fun x => x + (a : AddCircle L)) =
      fun x => x + ((a + b : ℝ) : AddCircle L) := by
    ext x : 1
    simp only [Function.comp_apply,add_assoc, AddCircle.coe_add]
  have h := (Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_add_right volume (b : AddCircle L))
    (measurePreserving_add_right volume (a : AddCircle L))).symm
  refine h.trans ?_
  change _ = Lp.compMeasurePreserving _ (measurePreserving_add_right volume ((a+b : ℝ) : AddCircle L)) u
  congr 2

theorem slide_zero (u : Field L) : slide 0 u = u := by
  apply Lp.ext
  filter_upwards [slide_ae 0 u] with x hx
  simpa using hx

def move (c t : ℝ) : Field L ≃ₗᵢ[ℝ] Field L where
  toFun := slide (L:=L) (c*t)
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (slide (c*t)).norm_map
  invFun := slide (-(c*t))
  left_inv := fun u => by rw [slide_add,neg_add_cancel,slide_zero]
  right_inv := fun u => by rw [slide_add,add_neg_cancel,slide_zero]

theorem moving (c : ℝ) : Mild.Free (move (L := L) c) where
  zero u := by change slide (c*0) u = u; rw [mul_zero, slide_zero]
  add s t u := by change slide (c*s) (slide (c*t) u) = slide (c*(s+t)) u; rw [slide_add,mul_add]
  joint := by
    let g : ℝ × Field L → C(AddCircle L, AddCircle L) :=
      fun p => ⟨fun x => x + ((c*p.1 : ℝ) : AddCircle L), continuous_id.add continuous_const⟩
    have hg : Continuous g := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_snd.add ((AddCircle.continuous_mk' L).comp
        (continuous_const.mul continuous_fst.fst))
    exact continuous_snd.compMeasurePreservingLp hg
      (fun p => measurePreserving_add_right volume ((c*p.1 : ℝ) : AddCircle L)) (by simp)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def pair (S : ℝ → E ≃ₗᵢ[ℝ] E) (T : ℝ → F ≃ₗᵢ[ℝ] F) (t : ℝ) :=
  LinearIsometryEquiv.withLpProdCongr 2 (S t) (T t)

theorem free_pair {S : ℝ → E ≃ₗᵢ[ℝ] E} {T : ℝ → F ≃ₗᵢ[ℝ] F}
    (hs : Mild.Free S) (ht : Mild.Free T) : Mild.Free (pair S T) where
  zero q := by
    change WithLp.toLp 2 (S 0 q.fst,T 0 q.snd) = q
    rw [hs.zero,ht.zero]; rfl
  add s t q := by
    change WithLp.toLp 2 (S s (S t q.fst),T s (T t q.snd)) =
      WithLp.toLp 2 (S (s+t) q.fst, T (s+t) q.snd)
    rw [hs.add,ht.add]
  joint := (WithLp.prod_continuous_toLp 2 E F).comp
    ((hs.joint.comp (continuous_fst.prodMk ((WithLp.continuous_fst 2 E F).comp continuous_snd))).prodMk
     (ht.joint.comp (continuous_fst.prodMk ((WithLp.continuous_snd 2 E F).comp continuous_snd))))

abbrev Pair (E F : Type*) := WithLp 2 (E × F)
abbrev State (L : ℝ) [Fact (0 < L)] (E F : Type*) :=
  Pair (Pair E F) (Pair (Field L) (Field L))

/-- Core and receiver fixed. The plus and minus characteristics translate oppositely. -/
def free (c : ℝ) : ℝ → State L E F ≃ₗᵢ[ℝ] State L E F :=
  pair (fun _ => LinearIsometryEquiv.refl ℝ (Pair E F)) (pair (move (-c)) (move c))

theorem free_group (c : ℝ) : Mild.Free (free (L:=L) (E:=E) (F:=F) c) :=
  free_pair ⟨fun _ => rfl, fun _ _ _ => rfl, continuous_snd⟩ (free_pair (moving _) (moving _))

end TriOctagon.PeriodicExchange
