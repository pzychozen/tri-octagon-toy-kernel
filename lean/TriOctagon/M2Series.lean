module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FieldSimp

/-! Local real expansions with a bounded remainder, retaining the extra
order from conjugation symmetry. All identities include the point t = 0. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open Filter Topology

def Bound (f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), |f t| ≤ C
def E2 (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ r : ℝ → ℝ, Bound r ∧
  ∀ᶠ t in 𝓝 (0 : ℝ), f t = a + t^2*b + t^4*r t
def O3 (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ q : ℝ → ℝ, E2 q a b ∧
  ∀ᶠ t in 𝓝 (0 : ℝ), f t = t*q t

variable {f g : ℝ → ℝ} {a b c d : ℝ}
theorem Bound.of_limit (h : Tendsto f (𝓝 0) (𝓝 a)) : Bound f := by
  refine ⟨|a| + 1, ?_⟩
  filter_upwards [h.abs.eventually (gt_mem_nhds (show |a| < |a|+1 by linarith))] with t ht
  exact le_of_lt ht
theorem Bound.const (a : ℝ) : Bound (fun _ => a) := of_limit tendsto_const_nhds
theorem Bound.add (h : Bound f) (k : Bound g) : Bound (fun t => f t + g t) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  exact ⟨A+B, by filter_upwards [hA,hB] with t u v using
    (abs_add_le _ _).trans (add_le_add u v)⟩
theorem Bound.sub (h : Bound f) (k : Bound g) : Bound (fun t => f t - g t) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  exact ⟨A+B, by filter_upwards [hA,hB] with t u v using
    (abs_sub _ _).trans (add_le_add u v)⟩
theorem Bound.mul (h : Bound f) (k : Bound g) : Bound (fun t => f t * g t) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := k
  refine ⟨A*B, ?_⟩
  filter_upwards [hA,hB] with t u v
  rw [abs_mul]
  exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
theorem Bound.pow (h : Bound f) (n : ℕ) : Bound (fun t => f t ^ n) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A^n, ?_⟩
  filter_upwards [hA] with t u
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) u _
theorem Bound.monomial (n : ℕ) : Bound (fun t => t ^ n) :=
  (Bound.of_limit (f:=fun t => t) (a:=0) tendsto_id).pow n
theorem Bound.comp (h : Bound f) (k : Tendsto g (𝓝 0) (𝓝 0)) : Bound (fun t => f (g t)) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,k.eventually hA⟩
theorem Bound.vanish (h : Bound f) : Tendsto (fun t => t^4 * f t) (𝓝 0) (𝓝 0) := by
  obtain ⟨A,hA⟩ := h
  apply squeeze_zero_norm' (a := fun t => |t|^4 * A)
  · filter_upwards [hA] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.pow 4).mul_const A

theorem E2.limit (h : E2 f a b) : Tendsto f (𝓝 0) (𝓝 a) := by
  obtain ⟨r,hr,H⟩ := h
  rw [tendsto_congr' H]
  have ht : Tendsto (fun t : ℝ => a + t^2*b) (𝓝 0) (𝓝 a) := by
    simpa using tendsto_const_nhds (x:=a) |>.add (((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).mul_const b)
  simpa using ht.add hr.vanish
theorem E2.congr (h : E2 f a b) (eq : f =ᶠ[𝓝 0] g) : E2 g a b := by
  obtain ⟨r,hr,H⟩ := h
  exact ⟨r,hr,eq.symm.trans H⟩
theorem E2.const (a : ℝ) : E2 (fun _ => a) a 0 :=
  ⟨_,Bound.const 0,by simp⟩
theorem E2.add (h : E2 f a b) (k : E2 g c d) : E2 (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨r,hr,H⟩ := h
  obtain ⟨s,hs,K⟩ := k
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [H,K] with t u v
  rw [u,v]
  ring
theorem E2.sub (h : E2 f a b) (k : E2 g c d) : E2 (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨r,hr,H⟩ := h
  obtain ⟨s,hs,K⟩ := k
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [H,K] with t u v
  rw [u,v]
  ring
theorem E2.mul (h : E2 f a b) (k : E2 g c d) :
    E2 (fun t => f t * g t) (a*c) (b*c+a*d) := by
  obtain ⟨r,hr,H⟩ := h
  obtain ⟨s,hs,K⟩ := k
  refine ⟨_,(((Bound.const a).mul hs).add (hr.mul (Bound.const c))).add
    (((Bound.const b).add ((Bound.monomial 2).mul hr)).mul
      ((Bound.const d).add ((Bound.monomial 2).mul hs))), ?_⟩
  filter_upwards [H,K] with t u v
  rw [u,v]
  ring
theorem E2.scale (h : E2 f a b) (c : ℝ) : E2 (fun t => c * f t) (c*a) (c*b) := by
  simpa using (E2.const c).mul h
theorem E2.shift (h : E2 f a b) : E2 (fun t => t^2 * f t) 0 a := by
  obtain ⟨r,hr,H⟩ := h
  refine ⟨_,(Bound.const b).add ((Bound.monomial 2).mul hr),?_⟩
  filter_upwards [H] with t u
  rw [u]
  ring
theorem E2.perturb (h : E2 f a b) (k : Bound g) : E2 (fun t => f t + t^4*g t) a b := by
  obtain ⟨r,hr,H⟩ := h
  refine ⟨_,hr.add k,?_⟩
  filter_upwards [H] with t u
  rw [u]
  ring
theorem E2.inv (h : E2 f a b) (ha : 0 < a) : E2 (fun t => (f t)⁻¹) a⁻¹ (-b/a^2) := by
  have L := h.limit
  obtain ⟨r,hr,H⟩ := h
  refine ⟨_,(((Bound.const (b^2)).add (((Bound.monomial 2).mul (Bound.const b)).mul hr)).sub
    ((Bound.const a).mul hr)).mul (Bound.of_limit ((L.mul_const (a^2)).inv₀ (by positivity))),?_⟩
  filter_upwards [H,L.eventually (lt_mem_nhds ha)] with t u v
  change 0 < f t at v
  field_simp
  rw [u]
  ring

theorem E2.sqrt (h : E2 f a b) (ha : 0 < a) :
    E2 (fun t => √(f t)) (√a) (b/(2*√a)) := by
  let m := b/(2*√a)
  have L := h.limit
  have D : Tendsto (fun t => √(f t) + (√a + t^2*m)) (𝓝 0) (𝓝 (√a + √a)) := by
    have H : Tendsto (fun t : ℝ => √a + t^2*m) (𝓝 0) (𝓝 (√a)) := by
      simpa using tendsto_const_nhds (x:=√a) |>.add (((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow 2).mul_const m)
    exact L.sqrt.add H
  have hd : 0 < √a + √a := by positivity
  obtain ⟨r,hr,H⟩ := h
  refine ⟨_,(hr.sub (Bound.const (m^2))).mul (Bound.of_limit (D.inv₀ hd.ne')),?_⟩
  filter_upwards [H,L.eventually (lt_mem_nhds ha),D.eventually (lt_mem_nhds hd)] with t u v z
  change 0 < f t at v
  change 0 < √(f t) + (√a + t^2*m) at z
  have hm : 2*√a*m=b := by unfold m; field_simp
  change √(f t) = √a + t^2*m + t^4*((r t - m^2)*(√(f t) + (√a + t^2*m))⁻¹)
  rw [← sub_eq_iff_eq_add', ← mul_assoc, ← div_eq_mul_inv, eq_div_iff z.ne']
  linear_combination Real.sq_sqrt v.le + u - Real.sq_sqrt ha.le - t^2*hm


theorem O3.congr (h : O3 f a b) (eq : f =ᶠ[𝓝 0] g) : O3 g a b := by
  obtain ⟨q,hq,H⟩ := h
  exact ⟨q,hq,eq.symm.trans H⟩
theorem O3.limit (h : O3 f a b) : Tendsto f (𝓝 0) (𝓝 0) := by
  obtain ⟨q,hq,H⟩ := h
  rw [tendsto_congr' H]
  simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul hq.limit
theorem O3.add (h : O3 f a b) (k : O3 g c d) : O3 (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨q,hq,H⟩ := h
  obtain ⟨r,hr,K⟩ := k
  refine ⟨_,hq.add hr,?_⟩
  filter_upwards [H,K] with t u v
  rw [u,v,mul_add]
theorem O3.sub (h : O3 f a b) (k : O3 g c d) : O3 (fun t => f t - g t) (a-c) (b-d) := by
  obtain ⟨q,hq,H⟩ := h
  obtain ⟨r,hr,K⟩ := k
  refine ⟨_,hq.sub hr,?_⟩
  filter_upwards [H,K] with t u v
  rw [u,v,mul_sub]
theorem O3.scale (h : O3 f a b) (c : ℝ) : O3 (fun t => c * f t) (c*a) (c*b) := by
  obtain ⟨q,hq,H⟩ := h
  refine ⟨_,hq.scale c,?_⟩
  filter_upwards [H] with t u
  rw [u]; ring
theorem O3.mulEven (h : O3 f a b) (k : E2 g c d) :
    O3 (fun t => f t * g t) (a*c) (b*c+a*d) := by
  obtain ⟨q,hq,H⟩ := h
  refine ⟨_,hq.mul k,?_⟩
  filter_upwards [H] with t u
  rw [u,mul_assoc]
theorem O3.divEven (h : O3 f a b) (k : E2 g c d) (hc : 0 < c) :
    O3 (fun t => f t / g t) (a/c) ((b-d*(a/c))/c) := by
  rw [show (b-d*(a/c))/c = b*c⁻¹+a*(-d/c^2) by field_simp; ring]
  simpa only [div_eq_mul_inv] using h.mulEven (k.inv hc)
theorem O3.mulOdd (h : O3 f a b) (k : O3 g c d) : E2 (fun t => f t * g t) 0 (a*c) := by
  obtain ⟨q,hq,H⟩ := h
  obtain ⟨r,hr,K⟩ := k
  apply (hq.mul hr).shift.congr
  filter_upwards [H,K] with t u v
  rw [u,v]; ring
theorem O3.remainder (h : O3 f a b) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), |f t - (a*t + b*t^3)| ≤ C*|t|^5 := by
  obtain ⟨q,⟨r,⟨C,hr⟩,hq⟩,H⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hr,hq,H] with t u v w
  rw [w,v,show t*(a+t^2*b+t^4*r t)-(a*t+b*t^3) = r t*t^5 by ring, abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right u (by positivity)

end TriOctagon.M2Series
