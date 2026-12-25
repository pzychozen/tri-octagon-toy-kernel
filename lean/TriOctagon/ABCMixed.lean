module

public import TriOctagon.ABCAtZero

/-! The mixed term in the limiting imaginary equation agrees with
the M2 cubic jet at *every* amplitude displacement. This calculation
is purely algebraic on jets, independent of the patch integrands. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic FlipJet

def unitJet (j : Site) : R := fun k => if k = j then 2 else 0
def Aff (a : U) (f : R → E) : Prop := ∀ z : R,
  val a (f z) = val a (f w) + ∑ j, (val a (z j) / 2 - half a j) *
    val a (f (unitJet j) - f zero)

variable {a : U} {f g : R → E}

theorem Aff.const (k : E) : Aff a (fun _ => k) := by
  intro z
  simp

theorem Aff.coord (i : Site) : Aff a (fun z => z i) := by
  intro z
  have h (j : Site) : val a (unitJet j i) = if i = j then 2 else 0 := by
    unfold unitJet
    split
    · rw [val_nat]; norm_num
    · simp
  simp [h,zero,half]
  ring

theorem Aff.add (hf : Aff a f) (hg : Aff a g) : Aff a (fun z => f z + g z) := by
  intro z
  simp only [val_add,val_sub]
  rw [hf z,hg z,add_add_add_comm,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [val_sub]
  ring

theorem Aff.sub (hf : Aff a f) (hg : Aff a g) : Aff a (fun z => f z - g z) := by
  intro z
  simp only [val_sub]
  rw [hf z,hg z,add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [val_sub]
  ring

theorem Aff.neg (hf : Aff a f) : Aff a (fun z => -(f z)) := by
  intro z
  simp only [val_neg,val_sub]
  rw [hf z,neg_add,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [val_sub]
  ring

theorem Aff.left (c : E) (hf : Aff a f) : Aff a (fun z => c * f z) := by
  intro z
  simp only [val_mul,val_sub]
  rw [hf z,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [val_sub]
  ring

theorem Aff.right (c : E) (hf : Aff a f) : Aff a (fun z => f z * c) := by
  intro z
  simp only [val_mul,val_sub]
  rw [hf z,add_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [val_sub]
  ring

theorem Aff.div (c : E) (hf : Aff a f) : Aff a (fun z => f z / c) :=
  Aff.right c.inv hf

theorem Aff.dot (b : R) {v : R → R} (hv : ∀ i, Aff a (fun z => v z i)) :
    Aff a (fun z => FlipJet.dot b (v z)) :=
  ((Aff.left (b 0) (hv 0)).add (Aff.left (b 1) (hv 1))).add (Aff.left (b 2) (hv 2))

theorem aff_re (i : Site) : Aff a (fun z => re₂ z i) := by
  simp only [re₂,JR,sum]
  repeat' first | apply Aff.const | apply Aff.coord | apply Aff.add | apply Aff.sub |
    apply Aff.left | apply Aff.right

theorem aff_im (i : Site) : Aff a (fun z => (im z i).cub) := by
  simp only [im]
  repeat' first | apply Aff.const | apply Aff.coord | apply Aff.add | apply Aff.neg |
    apply Aff.left | apply Aff.right

def linearAngle (i : Site) := (angle zero i).lin
def linearImag (i : Site) := (imag zero i).lin
def linearGauge := (FlipJet.gauge zero).lin

theorem im_linear (z : R) (i : Site) : (im z i).lin = M η i := rfl
theorem angle_linear (z : R) (i : Site) : (angle z i).lin = linearAngle i := rfl
theorem imag_linear (z : R) (i : Site) : (imag z i).lin = linearImag i := rfl
theorem gauge_linear (z : R) : (FlipJet.gauge z).lin = linearGauge := rfl

theorem aff_angle (i : Site) : Aff a (fun z => (angle z i).cub) := by
  simp only [angle,pair,φ,Odd.add,Odd.diff,Odd.scale,Odd.sin,Odd.atan,Odd.divEven,im_linear]
  repeat' first | apply Aff.const | apply aff_re | apply aff_im | apply Aff.add |
    apply Aff.sub | apply Aff.left | apply Aff.right

theorem aff_real (i : Site) : Aff a (fun z => real₂ z i) := by
  simp only [real₂,radius₂,Odd.cos₂,angle_linear,im_linear]
  exact ((aff_re i).add (Aff.const _)).add (Aff.const _)

theorem aff_imag (i : Site) : Aff a (fun z => (imag z i).cub) := by
  simp only [imag,Odd.sin,Odd.mulEven,radius₂,angle_linear,im_linear]
  repeat' first | apply Aff.const | apply aff_re | apply aff_angle | apply Aff.add |
    apply Aff.sub | apply Aff.left | apply Aff.right

theorem aff_gauge : Aff a (fun z => (FlipJet.gauge z).cub) := by
  simp only [FlipJet.gauge,Odd.atan,Odd.divEven,imag_linear]
  refine Aff.sub (Aff.div _ (Aff.sub ?_ (Aff.right _ ?_))) (Aff.const _)
  · exact Aff.dot _ (v := fun z j => (imag z j).cub) aff_imag
  · exact Aff.dot _ (v := real₂) aff_real

theorem aff_gauged (i : Site) : Aff a (fun z => (gaugedImag z i).cub) := by
  simp only [gaugedImag,Odd.diff,Odd.sin,Odd.mulEven,Odd.cos₂,imag_linear,gauge_linear]
  repeat' first | apply Aff.const | apply aff_gauge | apply aff_imag | apply aff_real |
    apply Aff.add | apply Aff.sub | apply Aff.left | apply Aff.right

theorem mixed_exact (u : U) (x : Strip.V) (z : R)
    (hz : ∀ j, val u (z j) / 2 = realPart x j) (b : Bool) :
    val u (FlipJet.dot (basisE b) (fun i => (gaugedImag z i).cub)) = source u x b := by
  have h := Aff.dot (a := u) (basisE b) (v := fun z i => (gaugedImag z i).cub) aff_gauged z
  rw [h,source]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hz]
  congr 1
  simp only [mixed,dot,sum,val_sub,val_add,val_mul]
  unfold unitJet
  ring

end TriOctagon.ABC
