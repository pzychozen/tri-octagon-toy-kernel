module

public import TriOctagon.M2Series
public import TriOctagon.FlipHost

/-! Exact native prestage on the M2 test curve, including the powers
above the slaved quadratic and cubic coefficients. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology

def model (x : BranchChart.U) := Alternating.paper x (val x m₁) 0
def curve (x : BranchChart.U) (v : R) (t : ℝ) : Alternating.Tri :=
  fun i => ⟨x i + t^2*(val x (v i)/2), t*val x (η i)⟩
def stage (x : BranchChart.U) (v : R) (t : ℝ) :=
  Native.pre (model x).ε (model x).g (model x).k (curve x v t)

theorem coefficient_well (x : U) (i : Site) : val x (k i) = (model x).k i := by
  unfold k model
  simp only [Alternating.paper]
  split_ifs <;> norm_num [val]

theorem coefficient_eps (x : U) : val x eps = 1/20 := by norm_num [eps,val]
theorem coefficient_three (x : U) : val x 3 = 3 := by rw [val_nat]; norm_num
theorem coefficient_two (x : U) : val x 2 = 2 := by rw [val_nat]; norm_num

def remR (x : U) (v : R) (i : Site) (t : ℝ) :=
  let X := val x (v i) / 2;
  -(3*x i*X^2 + X*val x (η i)^2 + t^2*X^3)/20
def remI (x : U) (v : R) (i : Site) :=
  -((val x (v i)/2)^2*val x (η i))/20

theorem pre_real {x : U} (fx : Mu x x = x) (v : R) (i : Site) (t : ℝ) :
    (stage x v t i).re = x i + t^2*val x (re₂ v i) + t^4*remR x v i t := by
  have hx := congrFun fx i
  have hv : (model x).ε = 1/20 := rfl
  have hg : (model x).g = 1/5 := rfl
  simp only [stage,Native.pre,Graph.lap_total,Graph.total,curve,← Complex.ofReal_pow,
    Complex.sq_norm,Complex.normSq_apply,hv,hg,remR]
  norm_num [pow_two]
  simp only [Mu,re₂,JR,d,diag,val_mul,val_add,val_sub,val_div,sumR,sum,FlipJet.sq,u,val_coord,
    coefficient_eps,coefficient_well,g_val,coefficient_three,coefficient_two,val_one] at hx ⊢
  linear_combination hx

theorem pre_imag (x : U) (v : R) (i : Site) (t : ℝ) :
    (stage x v t i).im = t*(val x (im v i).lin + t^2*val x (im v i).cub + t^4*remI x v i) := by
  have hv : (model x).ε = 1/20 := rfl
  have hg : (model x).g = 1/5 := rfl
  simp only [stage,Native.pre,Graph.lap_total,Graph.total,curve,← Complex.ofReal_pow,
    Complex.sq_norm,Complex.normSq_apply,hv,hg,remI]
  norm_num [pow_two]
  simp only [im,M,diag,val_mul,val_add,val_sub,val_neg,sum,FlipJet.sq,cube,u,val_coord,
    coefficient_eps,coefficient_well,g_val,coefficient_three,val_one]
  ring

theorem pre_jet {x : BranchChart.U} (fx : Mu x x = x) (v : R) (i : Site) :
    E2 (fun t => (stage x v t i).re) (x i) (val x (re₂ v i)) ∧
    O3 (fun t => (stage x v t i).im) (val x (im v i).lin) (val x (im v i).cub) := by
  have hc : Continuous (remR x v i) := by unfold remR; fun_prop
  refine ⟨⟨_,Bound.of_limit (hc.tendsto 0),Eventually.of_forall (pre_real fx v i)⟩,
    ⟨fun t => val x (im v i).lin + t^2*val x (im v i).cub + t^4*remI x v i,
      ⟨_,Bound.const _,Eventually.of_forall (fun _ => rfl)⟩,Eventually.of_forall (pre_imag x v i)⟩⟩

end TriOctagon.M2Series
