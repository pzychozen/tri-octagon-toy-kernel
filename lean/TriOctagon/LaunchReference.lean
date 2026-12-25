module
public import TriOctagon.LaunchEigen

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Probe
variable (b : Probe L)

def t (s : ℝ) := s/b.w
def shift (s : ℝ) := b.p.lifted b.base (b.t s)
def nativeRef (s : ℝ) := b.q₀ - (b.p.r^2/b.w^2*(1-cos s)) • b.link.adjoint b.f
def waveRef (s : ℝ) :=
  (sin s/b.w) • b.p.I b.f + (b.p.k*b.p.r^2/b.w^2*(1-cos s)) • (setLoad b.f : Sample L)
def ref (s : ℝ) : Block L := WithLp.toLp 2 (b.nativeRef s,b.waveRef s)
def waveRate (s : ℝ) :=
  (sin s/b.w) • b.p.injRate b.f -
  (b.p.k*b.p.r^2/b.w^2*(1-cos s)) • (b.p.k • b.p.I b.f)
def loss (s : ℝ) : Block L := WithLp.toLp 2 (0, (sin s/b.w) • b.p.W b.f)
def jet (s : ℝ) := b.p.A (b.p.U (b.t s))
def vel (s : ℝ) := b.w⁻¹ • (b.p.tanLin b.base (b.shift s) (b.jet s) + b.p.N (b.shift s))
def velRef (s : ℝ) := b.w⁻¹ • (b.p.tanLin b.base (b.ref s) (b.waveRate s) - b.loss s)

theorem init : b.shift 0 = WithLp.toLp 2 (b.q₀,(0:Sample L)) ∧ b.ref 0 = b.shift 0 := by
  have he : b.p.X 0 = b.p.x := by rw [Setup.X,b.p.initial]; rfl
  simp only [shift,t,zero_div,Setup.lifted,he,b.p.start,ref,nativeRef,waveRef,
    cos_zero,sub_self,mul_zero,zero_smul,sub_zero,sin_zero,zero_div,add_zero,q₀,and_self]

theorem linear_ref (s : ℝ) : b.p.LinearAt (b.waveRef s) (b.waveRate s) := by
  have he := b.p.scaled (b.p.injection b.f) (sin s/b.w)
  have hf := b.p.scaled (b.p.load_lin b.f) (b.p.k*b.p.r^2/b.w^2*(1-cos s))
  unfold Setup.LinearAt at he hf ⊢
  unfold waveRef waveRate Setup.injRate
  rw [map_add]
  have hj := he.add hf
  rw [smul_neg] at hj
  convert hj using 1
  abel

theorem moving (s : ℝ) : HasDerivAt b.shift (b.vel s) s := by
  have h := b.p.lift_eq b.base (b.zero_drive _) (b.t s)
  have hh : HasDerivAt b.t b.w⁻¹ s := by unfold t; simpa using (hasDerivAt_id' s).div_const b.w
  exact h.scomp s hh

theorem y_ref (s : ℝ) : b.p.Y (b.waveRef s) = (sin s/b.w) • b.p.r^2 • b.f := by
  have h : b.p.Y (setLoad b.f) = 0 := by
    change b.p.B.adjoint ((√2)⁻¹ • ((0:Field L)+0)) = 0
    simp
  rw [waveRef,map_add,map_smul,map_smul,h,smul_zero,add_zero,b.p.YI]

theorem d_nativeRef (s : ℝ) : HasDerivAt b.nativeRef
    (b.w⁻¹ • (-b.link.adjoint (b.p.Y (b.waveRef s)))) s := by
  have hc := (((hasDerivAt_cos s).const_sub 1).const_mul
    (b.p.r^2/b.w^2)).smul_const (b.link.adjoint b.f)
  convert hc.const_sub b.q₀ using 1
  · rfl
  rw [b.y_ref,map_smul,map_smul]
  match_scalars
  ring

theorem d_waveRef (s : ℝ) : HasDerivAt b.waveRef
    (b.w⁻¹ • (b.waveRate s + b.p.I (b.link (b.nativeRef s)) -
      (sin s/b.w) • b.p.W b.f)) s := by
  have h1 := ((hasDerivAt_sin s).div_const b.w).smul_const (b.p.I b.f)
  have h2 := (((hasDerivAt_cos s).const_sub 1).const_mul (b.p.k*b.p.r^2/b.w^2)).smul_const
    (setLoad b.f : Sample L)
  have hw := b.wp
  convert h1.add h2 using 1
  · rfl
  rw [waveRate,Setup.injRate,nativeRef,map_sub,map_smul,map_smul,b.eigen,
    show b.link b.q₀=b.f from rfl,map_sub,map_smul,map_smul]
  match_scalars <;> field_simp <;>
    first | ring1 | linear_combination (1 - cos s) * b.balance

theorem reference (s : ℝ) : HasDerivAt b.ref (b.velRef s) s := by
  let M := (WithLp.prodContinuousLinearEquiv 2 ℝ Six (Sample L)).symm.toContinuousLinearMap
  have h := M.hasFDerivAt.comp_hasDerivAt s ((b.d_nativeRef s).prodMk (b.d_waveRef s))
  convert h using 1
  · rfl
  · simp only [velRef,Setup.tanLin,ref,← WithLp.toLp_sub,← WithLp.toLp_smul,loss,
      Prod.mk_sub_mk,Prod.smul_mk,sub_zero,
      show ∀ x y, (WithLp.toLp 2 (x,y) : Block L).fst = x by intros; rfl,
      show ∀ x y, (WithLp.toLp 2 (x,y) : Block L).snd = y by intros; rfl]
    rfl

end Probe
end TriOctagon.EmptyLaunch
