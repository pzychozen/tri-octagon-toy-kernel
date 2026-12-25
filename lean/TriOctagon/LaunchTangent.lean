module
public import TriOctagon.ActualCredit
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

abbrev Block (L : ℝ) [Fact (0 < L)] := Pair Six (Sample L)

namespace Setup
variable (p : Setup L)

def T (a : Six) : Six →L[ℝ] Two := (p.n/√2) • jac p.D a
def N (z : Block L) : Block L := WithLp.toLp 2
  ((-(p.n/2)) • (jac p.D z.fst).adjoint (p.Y z.snd),
    (p.n/2) • p.I (p.D z.fst z.fst))
def coeff := p.n/2 * p.gain * p.r

theorem rem_bound (z : Block L) : ‖p.N z‖ ≤ p.coeff * ‖z‖^2 := by
  have hn := p.hn
  have hg := p.gain_pos
  have hr := p.rp
  have ht : ‖(jac p.D z.fst).adjoint (p.Y z.snd)‖ ≤ p.gain * ‖z.fst‖ * (p.r * ‖z.snd‖) := by
    apply ((jac p.D z.fst).adjoint.le_opNorm _).trans
    rw [adjoint.norm_map]
    exact mul_le_mul (LaunchLaw.derivative _ _ _ _) (p.Y_norm _) (norm_nonneg _) (by positivity)
  have he : ‖p.N z‖^2 ≤ (p.coeff*‖z.fst‖*‖z.snd‖)^2 +
      (p.coeff*‖z.fst‖^2/2)^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(-(p.n/2)) • (jac p.D z.fst).adjoint (p.Y z.snd)‖^2 +
      ‖(p.n/2) • p.I (p.D z.fst z.fst)‖^2 ≤ _
    apply add_le_add
    · apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ p.n/2)).trans_eq
        (by unfold coeff; ring)
    · apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),p.I_norm]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (LaunchLaw.size p.g p.b p.δ z.fst) hr.le) (show 0 ≤ p.n/2 by positivity)).trans_eq ?_
      unfold coeff gain
      ring
  have hC : 0 ≤ p.coeff := by unfold coeff; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply he.trans
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith [sq_nonneg (p.coeff*‖z.fst‖^2),sq_nonneg (p.coeff*‖z.snd‖^2),
    sq_nonneg (p.coeff*‖z.fst‖*‖z.snd‖)]

def tanLin (a : Six) (z : Block L) (w : Sample L) : Block L :=
  WithLp.toLp 2 (-((p.T a).adjoint (p.Y z.snd)),w + p.I (p.T a z.fst))

theorem tan_skew (a : Six) {z : Block L} {w : Sample L} (h : p.LinearAt z.snd w) :
    ⟪z,p.tanLin a z w⟫ = 0 := by
  change ⟪z.fst,-((p.T a).adjoint (p.Y z.snd))⟫ + ⟪z.snd,w + p.I (p.T a z.fst)⟫ = 0
  rw [inner_neg_right,adjoint_inner_right,inner_add_right,p.adj,p.skew h,zero_add,
    real_inner_comm,neg_add_cancel]

theorem tan_sub (a : Six) (z y : Block L) (w u : Sample L) :
    p.tanLin a z w - p.tanLin a y u = p.tanLin a (z-y) (w-u) := by
  simp only [tanLin,← WithLp.toLp_sub,Prod.mk_sub_mk,WithLp.sub_fst,WithLp.sub_snd,map_sub]
  congr 2 <;> abel

def lifted (a : Six) (t : ℝ) : Block L := WithLp.toLp 2 (√2 • (p.X t-a),p.U t)

theorem lift_eq (a : Six) (ha : p.D a a = 0) (s : ℝ) :
    HasDerivAt (p.lifted a) (p.tanLin a (p.lifted a s) (p.A (p.U s)) + p.N (p.lifted a s)) s := by
  have hx := ((p.native s).sub_const a).const_smul (√2)
  have hv := (p.actual s).2
  let B := (WithLp.prodContinuousLinearEquiv 2 ℝ Six (Sample L)).symm.toContinuousLinearMap
  have ht := B.hasFDerivAt.comp_hasDerivAt s (hx.prodMk hv)
  have he : p.D (p.X s-a) (p.X s-a) + jac p.D a (p.X s-a) = p.F s := by
    simp only [jac,add_apply,flip_apply,map_sub,sub_apply,ha,F]
    abel
  have hm : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hh : p.n/√2 = p.n*√2/2 := by
    rw [div_eq_iff (by positivity : √2 ≠ 0)]
    linear_combination -p.n/2 * hm
  convert ht using 1
  · rfl
  change _ = WithLp.toLp 2 (√2 • ((-(p.n/2)) • (jac p.D (p.X s)).adjoint (p.Y (p.U s))),
    p.A (p.U s) + p.n • p.I (p.F s))
  simp only [N,tanLin,lifted,← WithLp.toLp_add,Prod.mk_add_mk,
    show ∀ x y, (WithLp.toLp 2 (x,y) : Block L).fst = x by intros; rfl,
    show ∀ x y, (WithLp.toLp 2 (x,y) : Block L).snd = y by intros; rfl,T]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · simp only [map_smul,map_sub,sub_apply,smul_apply,hh]
    module
  · simp only [map_smul,smul_apply,smul_smul,hm]
    rw [← he,map_add]
    match_scalars <;> field_simp

end Setup
end TriOctagon.EmptyLaunch
