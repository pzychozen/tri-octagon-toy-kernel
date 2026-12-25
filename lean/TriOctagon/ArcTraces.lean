module

public import TriOctagon.CutBalance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.L2Space

/-! The one-dimensional H¹ representative convention is an absolutely
continuous function whose classical a.e. derivative is square-integrable.
Traces always use this representative, never a point value of an L² class. -/
@[expose] public section
noncomputable section

namespace TriOctagon.ArcTraces

open MeasureTheory Filter Set CarrierWork CutBalance Shell
open scoped Interval RealInnerProductSpace

abbrev measure (l r : ℝ) := volume.restrict (Ioc l r)
abbrev Space (l r : ℝ) := Lp ℝ 2 (measure l r)

variable {l r : ℝ} {X Y Xs Ys : Space l r} {x y : ℝ → ℝ}

structure Rep (X Xs : Space l r) (x : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval x l r
  value : (fun s => X s) =ᵐ[measure l r] x
  slope : (fun s => Xs s) =ᵐ[measure l r] deriv x

theorem pairing (hl : l ≤ r) (hx : (fun s => X s) =ᵐ[measure l r] x)
    (hy : (fun s => Y s) =ᵐ[measure l r] y) :
    ⟪X,Y⟫ = ∫ s in l..r, x s*y s := by
  rw [L2.inner_def,intervalIntegral.integral_of_le hl]
  apply integral_congr_ae
  filter_upwards [hx,hy] with s hs ht
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hs ht

theorem traces (hl : l ≤ r) (hx : Rep X Xs x) (hy : Rep Y Ys y) :
    ⟪X,Ys⟫ + ⟪Y,Xs⟫ = x r*y r - x l*y l := by
  rw [pairing hl hx.value hy.slope,real_inner_comm Xs Y,pairing hl hx.slope hy.value,
    hx.ac.integral_mul_deriv_eq_deriv_mul hy.ac]
  ring

theorem periodic (hl : l ≤ r) (hx : Rep X Xs x) (hy : Rep Y Ys y)
    (hx' : x r = x l) (hy' : y r = y l) : ⟪X,Ys⟫ + ⟪Y,Xs⟫ = 0 := by
  rw [traces hl hx hy,hx',hy',sub_self]

theorem energy_ac {E : Type*} [NormedAddCommGroup E] {P Q : ℝ → E}
    {a b : ℝ} (hp : AbsolutelyContinuousOnInterval P a b)
    (hq : AbsolutelyContinuousOnInterval Q a b) : AbsolutelyContinuousOnInterval (energy P Q) a b := by
  have h₁ := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hp
  have h₂ := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hq
  have hh := ((h₁.fun_mul h₁).add (h₂.fun_mul h₂)).const_mul (1/2)
  convert hh using 1
  funext s
  simp only [energy,Function.comp_apply,Pi.add_apply]
  ring

theorem energy_integral (hl : l ≤ r) (hx : Rep X Xs x) (hy : Rep Y Ys y) :
    (‖X‖^2+‖Y‖^2)/2 = ∫ s in l..r, density (x s) (y s) := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pairing hl hx.value hx.value,pairing hl hy.value hy.value,
    ← intervalIntegral.integral_add (hx.ac.fun_mul hx.ac).continuousOn.intervalIntegrable
      (hy.ac.fun_mul hy.ac).continuousOn.intervalIntegrable]
  simp only [density,sq,div_eq_mul_inv,intervalIntegral.integral_mul_const]

structure Law (P Q G : ℝ → Space l r) (p q : Field) (c t : ℝ) : Prop where
  step : ∃ ps qs : Space l r, Rep (P t) ps (p t) ∧ Rep (Q t) qs (q t) ∧
    HasDerivAt P (G t - c • qs) t ∧ HasDerivAt Q (-(c • ps)) t

def ends (p q : Field) (c l r : ℝ) (upper : Bool) (t : ℝ) :=
  current p q c t (if upper then l else r)

variable {P Q G : ℝ → Space l r} {p q : Field} {c t : ℝ}

theorem restricted (hl : l ≤ r) (h : Law P Q G p q c t) :
    Restricted P Q G (ends p q c l r) c t := by
  obtain ⟨ps,qs,hp,hq,h₁,h₂⟩ := h.step
  refine ⟨ps,qs,h₁,h₂,?_⟩
  rw [traces hl hp hq]
  simp [ends,current,flux]
  ring

abbrev Arc := Space (cut true) (cut false)

structure Solution (P Q G : ℝ → Arc) (p q g : Field) (c a b : ℝ) : Prop where
  cp : AbsolutelyContinuousOnInterval P a b
  cq : AbsolutelyContinuousOnInterval Q a b
  fields : ∀ t, ∃ ps qs, Rep (P t) ps (p t) ∧ Rep (Q t) qs (q t)
  law : ∀ᵐ t, t ∈ Ι a b → Law P Q G p q c t ∧
    (fun s => G t s) =ᵐ[measure (cut true) (cut false)] (g t)

variable {P₀ Q₀ G₀ : ℝ → Arc} {g : Field} {a b : ℝ}

theorem arc_eq (h : Solution P₀ Q₀ G₀ p q g c a b) :
    arcEnergy p q = energy P₀ Q₀ := by
  funext s
  obtain ⟨_,_,hp,hq⟩ := h.fields s
  exact (energy_integral short_arc.2.1.le hp hq).symm

theorem arc_ac (h : Solution P₀ Q₀ G₀ p q g c a b) :
    AbsolutelyContinuousOnInterval (arcEnergy p q) a b := by
  rw [arc_eq h]
  exact energy_ac h.cp h.cq

theorem arc_ae (h : Solution P₀ Q₀ G₀ p q g c a b) (i : Panel) :
    ∀ᵐ t, t ∈ Ι a b → HasDerivAt (arcEnergy p q) (net p q g c i t) t := by
  rw [arc_eq h]
  filter_upwards [h.law] with s hs hmem
  obtain ⟨hl,hg⟩ := hs hmem
  obtain ⟨_,_,hp,_⟩ := h.fields s
  have hd := strong_derivative (restricted short_arc.2.1.le hl) i
  rw [pairing short_arc.2.1.le hp.value hg] at hd
  exact hd

theorem arc_integrated (h : Solution P₀ Q₀ G₀ p q g c a b) (i : Panel) :
    arcEnergy p q b - arcEnergy p q a = ∫ t in a..b, net p q g c i t := by
  rw [← (arc_ac h).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [arc_ae h i] with s hs hmem
  exact (hs hmem).deriv

end TriOctagon.ArcTraces
