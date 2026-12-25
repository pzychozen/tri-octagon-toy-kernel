module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import TriOctagon.Native

/-! The analytic part of the CA04 certificate, with the derivative and centre
bounds explicit. A row sum below one suffices in the ordinary product metric. -/
@[expose] public section
namespace TriOctagon.ReturnBox
open Filter Topology Set
open scoped NNReal

abbrev Plane := ℝ × ℝ
def region (c r : Plane) : Set Plane := {x | |x.1-c.1| ≤ r.1 ∧ |x.2-c.2| ≤ r.2}

def Row (c r m : Plane) (f : Plane → ℝ) :=
  ∃ D : Plane → Plane →L[ℝ] ℝ, ∀ x ∈ region c r,
    HasFDerivAt f (D x) x ∧ ∀ v, |D x v| ≤ m.1*|v.1|+m.2*|v.2|

variable {c r m x y : Plane} {f : Plane → ℝ}

theorem interpolate {a b d w t : ℝ} (ha : |a-d| ≤ w) (hb : |b-d| ≤ w)
    (ht : t ∈ Icc (0:ℝ) 1) : |b + t*(a-b) - d| ≤ w := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha₁ ht.1,
      mul_le_mul_of_nonneg_left hb₁ (sub_nonneg.mpr ht.2)]
  · nlinarith [mul_le_mul_of_nonneg_left ha₂ ht.1,
      mul_le_mul_of_nonneg_left hb₂ (sub_nonneg.mpr ht.2)]

theorem increment (h : Row c r m f) (hx : x ∈ region c r) (hy : y ∈ region c r) :
    |f x - f y| ≤ m.1*|x.1-y.1| + m.2*|x.2-y.2| := by
  obtain ⟨D,hD⟩ := h
  let p := fun t : ℝ => (y.1+t*(x.1-y.1),y.2+t*(x.2-y.2))
  have hp (t : ℝ) : HasDerivAt p (x-y) t := by
    change HasDerivAt p (x.1-y.1,x.2-y.2) t
    simpa [p] using
      (((hasDerivAt_id' t).mul_const (x.1-y.1)).const_add y.1).prodMk
        (((hasDerivAt_id' t).mul_const (x.2-y.2)).const_add y.2)
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ region c r :=
    ⟨interpolate hx.1 hy.1 ht,interpolate hx.2 hy.2 ht⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f ∘ p) (f' := fun t => D (p t) (x-y))
    (C := m.1*|x.1-y.1| + m.2*|x.2-y.2|)
    (fun t ht => ((hD _ (hr t ht)).1.comp_hasDerivAt t (hp t)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hD _ (hr t ⟨ht.1,ht.2.le⟩)).2 _)
  simpa [p,Real.norm_eq_abs] using hh

theorem metric {q : ℝ≥0} (h : Row c r m f)
    (ha : 0 ≤ m.1) (hb : 0 ≤ m.2) (hq : m.1 + m.2 ≤ q)
    (hx : x ∈ region c r) (hy : y ∈ region c r) :
    dist (f x) (f y) ≤ q * dist x y := by
  rw [Real.dist_eq]
  apply (increment h hx hy).trans
  have hd := mul_le_mul_of_nonneg_right hq (dist_nonneg (x := x) (y := y))
  rw [add_mul] at hd
  apply le_trans _ hd
  simp only [Prod.dist_eq,Real.dist_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

theorem inward {z e w : ℝ} (h : Row c r m f) (ha : 0 ≤ m.1) (hb : 0 ≤ m.2)
    (hw : m.1*r.1 + m.2*r.2 + e < w) (hc : |f c-z| ≤ e)
    (hx : x ∈ region c r) (ho : c ∈ region c r) : |f x-z| < w := by
  have hu := (increment h hx ho).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hx.2 hb))
  exact lt_of_le_of_lt (abs_sub_le (f x) (f c) z) ((add_le_add hu hc).trans_lt hw)


structure Checks (r e u v : Plane) (q : ℝ≥0) : Prop where
  positive : 0 < r.1 ∧ 0 < r.2
  signs : 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ 0 ≤ v.1 ∧ 0 ≤ v.2
  first : u.1*r.1 + u.2*r.2 + e.1 < r.1
  second : v.1*r.1 + v.2*r.2 + e.2 < r.2
  small : q < 1
  sums : u.1 + u.2 ≤ q ∧ v.1 + v.2 ≤ q

structure Evidence (T : Plane → Plane) (c r e u v : Plane) : Prop where
  residual : |(T c).1-c.1| ≤ e.1 ∧ |(T c).2-c.2| ≤ e.2
  first : Row c r u (fun t => (T t).1)
  second : Row c r v (fun t => (T t).2)

def Attracts (T : Plane → Plane) (s : Set Plane) (a : Plane) :=
  a ∈ s ∧ T a = a ∧ (∀ b ∈ s, T b = b → b = a) ∧
  ∀ b ∈ s, Tendsto (fun n : ℕ => T^[n] b) atTop (𝓝 a)

theorem attraction {e u v : Plane} {q : ℝ≥0} {T : Plane → Plane}
    (hc : Checks r e u v q) (ht : Evidence T c r e u v) :
    ∃ a, Attracts T (region c r) a := by
  have ho : c ∈ region c r := by simpa [region] using And.intro hc.positive.1.le hc.positive.2.le
  obtain ⟨hu,hu',hv,hv'⟩ := hc.signs
  have hs : MapsTo T (region c r) (region c r) := by
    intro x hx
    exact ⟨(inward ht.first hu hu' hc.first ht.residual.1 hx ho).le,
      (inward ht.second hv hv' hc.second ht.residual.2 hx ho).le⟩
  have H {x y} (hx : x ∈ region c r) (hy : y ∈ region c r) :
      dist (T x) (T y) ≤ q * dist x y := by
    rw [Prod.dist_eq]
    exact max_le (metric ht.first hu hu' hc.sums.1 hx hy)
      (metric ht.second hv hv' hc.sums.2 hx hy)
  have hcon : ContractingWith q (hs.restrict T _ _) :=
    ⟨hc.small,lipschitzWith_iff_dist_le_mul.mpr fun x y => H x.property y.property⟩
  have hcl : IsClosed (region c r) :=
    (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
  obtain ⟨a,ha,hta,_⟩ := hcon.exists_fixedPoint' hcl.isComplete hs ho (edist_ne_top _ _)
  change T a = a at hta
  have uniq (b) (hb : b ∈ region c r) (hf : T b = b) : b = a := by
    by_contra hn
    have hle := H hb ha
    rw [hf,hta] at hle
    have hq : (q:ℝ) < 1 := by exact_mod_cast hc.small
    exact (mul_lt_of_lt_one_left (dist_pos.mpr hn) hq).not_ge hle
  refine ⟨a,ha,hta,uniq,fun b hb => ?_⟩
  obtain ⟨d,hd,htd,htend,_⟩ := hcon.exists_fixedPoint' hcl.isComplete hs hb (edist_ne_top _ _)
  rwa [uniq d hd htd] at htend

end TriOctagon.ReturnBox
