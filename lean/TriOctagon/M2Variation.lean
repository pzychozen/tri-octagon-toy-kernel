module

public import TriOctagon.M2Taylor
public import TriOctagon.M2Left

/-! Vary the cubic embedding freely and allow μ = ν t² + O(t⁴).
The real and imaginary remainders of the input may be arbitrary bounded
multiples of t⁴ and t⁵ respectively. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Alternating (Tri)

structure Input (x : U) (v : R) (z : U) (y : ℝ → Tri) : Prop where
  re (i : Site) : E2 (fun t => (y t i).re) (x i) (val x (v i)/2)
  im (i : Site) : O3 (fun t => (y t i).im) (val x (η i)) (z i)

def pre (x : U) (y : ℝ → Tri) (t : ℝ) :=
  Native.pre (1/20) (1/5) (model x).k (y t)

def Shift (x : U) (f : ℝ → ℝ) (p : FlipJet.Odd) (δ : ℝ) :=
  O3 f (val x p.lin) (val x p.cub + δ)

variable {x z : U} {v : R} {y : ℝ → Tri} {f g : ℝ → ℝ}
  {p q : FlipJet.Odd} {δ γ : ℝ}

theorem Shift.add (hf : Shift x f p δ) (hg : Shift x g q γ) :
    Shift x (fun t => f t + g t) (p.add q) (δ+γ) := by
  unfold Shift
  rw [FlipJet.Odd.add]
  simp only [val_add]
  rw [add_add_add_comm]
  exact O3.add hf hg
theorem Shift.diff (hf : Shift x f p δ) (hg : Shift x g q γ) :
    Shift x (fun t => f t - g t) (p.diff q) (δ-γ) := by
  unfold Shift
  simp only [FlipJet.Odd.diff,val_sub]
  rw [sub_add_sub_comm]
  exact O3.sub hf hg
theorem Shift.scale (hf : Shift x f p δ) (s : E) :
    Shift x (fun t => val x s * f t) (p.scale s) (val x s * δ) := by
  unfold Shift
  simp only [FlipJet.Odd.scale,val_mul]
  rw [← mul_add]
  exact O3.scale hf _
theorem Shift.sin (hf : Shift x f p δ) :
    Shift x (fun t => Real.sin (f t)) p.sin δ := by
  have hs : val x 6 = 6 := by rw [val_nat]; norm_num
  simp only [Shift,FlipJet.Odd.sin,val_sub,cube,val_div,val_mul,hs]
  convert O3.sin hf using 1
  ring
theorem Shift.cos (hf : Shift x f p δ) : E2 (fun t => Real.cos (f t)) 1 (val x p.cos₂) := by
  simp only [FlipJet.Odd.cos₂,FlipJet.sq,val_div,val_neg,val_mul,coefficient_two]
  exact O3.cos hf
theorem Shift.mulEven (hf : Shift x f p δ) {a b : E} (hg : E2 g (val x a) (val x b)) :
    Shift x (fun t => f t * g t) (p.mulEven a b) (δ*val x a) := by
  simp only [Shift,FlipJet.Odd.mulEven,val_add,val_mul]
  convert O3.mulEven hf hg using 1
  ring
theorem Shift.modulate (hf : Shift x f p δ) {a : E} {b : ℝ} (hg : E2 g (val x a) b) :
    Shift x (fun t => g t * f t) (p.scale a) (val x a*δ + b*val x p.lin) := by
  simp only [Shift,FlipJet.Odd.scale,val_mul]
  convert O3.mulEven hf hg using 1
  · funext t; ring
  · ring
  · ring
theorem Shift.arg {Y : ℝ → ℂ} {a b : E}
    (hr : E2 (fun t => (Y t).re) (val x a) (val x b))
    (hi : Shift x (fun t => (Y t).im) p δ) (ha : 0 < val x a) :
    Shift x (fun t => (Y t).arg) (p.divEven a b).atan (δ / val x a) := by
  simp only [Shift,FlipJet.Odd.divEven,FlipJet.Odd.atan,cube,val_div,val_sub,val_mul,
    coefficient_three]
  convert arg_jet (z:=Y) hr hi ha using 1
  ring

theorem Input.pre_jet (hy : Input x v z y) (fx : Mu x x = x) (i : Site) :
    E2 (fun t => (pre x y t i).re) (x i) (val x (re₂ v i)) ∧
    Shift x (fun t => (pre x y t i).im) (FlipJet.im v i) (Mu x z i) := by
  have hr := hy.re i
  have hi := hy.im i
  have ha := (E2.const ((model x).k i)).sub ((hr.mul hr).add (hi.mulOdd hi))
  have hs := (((hy.re 0).add (hy.re 1)).add (hy.re 2)).sub (hr.scale 3)
  have ht := (((hy.im 0).add (hy.im 1)).add (hy.im 2)).sub (hi.scale 3)
  have hx := congrFun fx i
  constructor
  · convert (hr.add ((hr.mul ha).scale (1/20))).add (hs.scale (1/5)) using 1
    · funext t
      simp only [pre,Native.pre,Graph.lap_total,Graph.total,← Complex.ofReal_pow,
        Complex.sq_norm,Complex.normSq_apply]
      norm_num [pow_two]
      ring
    · simp only [Mu,diag,val_mul,val_add,val_sub,sumR,FlipJet.sq,u,val_coord,
        coefficient_eps,coefficient_well,g_val,coefficient_three,val_one] at hx
      linear_combination -hx
    · simp only [re₂,JR,d,val_mul,val_add,val_sub,val_div,sum,FlipJet.sq,u,val_coord,
        coefficient_eps,coefficient_well,g_val,coefficient_three,coefficient_two,val_one]
      ring
  · unfold Shift
    convert (hi.add ((hi.mulEven ha).scale (1/20))).add (ht.scale (1/5)) using 1
    · funext t
      simp only [pre,Native.pre,Graph.lap_total,Graph.total,← Complex.ofReal_pow,
        Complex.sq_norm,Complex.normSq_apply]
      norm_num [pow_two]
      ring
    all_goals
      simp only [FlipJet.im,Mu,M,diag,val_mul,val_add,val_sub,val_neg,sum,sumR,FlipJet.sq,
        cube,u,val_coord,coefficient_eps,coefficient_well,g_val,coefficient_three,val_one]
      ring

end TriOctagon.M2Series
