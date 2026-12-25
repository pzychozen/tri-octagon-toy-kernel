module

public import TriOctagon.Stores
public import TriOctagon.Graph
public import TriOctagon.Symmetry

/-! # GM02 magnetic work for the specified Fourier preparation -/

@[expose] public section
noncomputable section
namespace TriOctagon.Magnetic
open Readouts Native Stores

def input (i : ZMod 3) : ℂ :=
  if i = 0 then 1 else if i = 1 then ⟨-1/2,-Real.sqrt 3/2⟩ else ⟨-1/2,Real.sqrt 3/2⟩

def gain (i : ZMod 3) : ℝ :=
  if i = 0 then 9499/10000 else if i = 1 then 9500/10000 else 9501/10000

def endpoint : Triad := fun i => (gain i : ℂ)*input i

private theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem hz : (2 : ZMod 3) ≠ 0 := by decide
private theorem ho : (2 : ZMod 3) ≠ 1 := by decide

theorem input_unit (i : ZMod 3) : ‖input i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq]
  unfold input
  split_ifs <;> norm_num [Complex.normSq_apply] <;> linear_combination sq3/4

theorem input_cube (i : ZMod 3) : (input i)^3 = 1 := by
  unfold input
  split_ifs <;> apply Complex.ext <;>
    norm_num [pow_succ,Complex.mul_re,Complex.mul_im] <;> ring_nf <;>
    first | rw [sq3]; ring1
          | rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * 3 by
              rw [pow_succ,sq3,mul_comm]]; ring1

theorem input_sum : Graph.total input = 0 := by
  apply Complex.ext <;> norm_num [Graph.total,input,hz,ho]
  ring

theorem prestage : pre (1/10) (1/60) npcWells input = endpoint := by
  funext i
  simp only [pre,input_unit,Graph.lap_total,input_sum,endpoint]
  unfold gain npcWells
  split_ifs <;> push_cast <;> ring

theorem native_step (l : ℝ) : step (1/10) (1/60) l npcWells input = endpoint := by
  have h (i : ZMod 3) : (3:ℕ) • ((endpoint i).arg : Real.Angle) = 0 := by
    have hp : 0 < gain i := by unfold gain; split_ifs <;> norm_num
    rw [endpoint,Complex.arg_ofReal_mul hp, ← Complex.arg_pow_coe_angle,input_cube]
    simp
  have hp (i j : ZMod 3) : pair (endpoint i) (endpoint j) = 0 := by
    rw [Symmetry.pair_angle,smul_sub,h,h,sub_self]
    simp
  rw [step,prestage]
  funext i
  simp [sync,kick,hp]

theorem silent : wx input = 0 ∧ wy input = 0 ∧ intensity input = 3 := by
  have h (i : ZMod 3) : Complex.normSq (input i) = 1 := by
    rw [Complex.normSq_eq_norm_sq,input_unit,one_pow]
  rw [intensity,h,h,h]
  norm_num [wx,wy,cA,cB,cC,area,input,hz,ho]
  constructor <;> ring

theorem exposed :
    wx endpoint = Real.sqrt 3/200000000 ∧ wy endpoint = 57/400000 ∧
    axialSq endpoint = 812250003/40000000000000000 := by
  have h₁ : wx endpoint = Real.sqrt 3 / 200000000 := by
    norm_num [wx,cA,cB,cC,area,endpoint,gain,input,hz,ho]
    ring
  have h₂ : wy endpoint = 57/400000 := by
    norm_num [wy,cA,cC,area,endpoint,gain,input,hz,ho]
    ring_nf
    rw [sq3]
    norm_num
  refine ⟨h₁,h₂,?_⟩
  rw [axialSq,h₁,h₂,div_pow,sq3]
  norm_num

def axial (x : Triad) : V := fun i => if i = 0 then wx x else if i = 1 then wy x else 0
def zAxis : V := fun i => if i = 2 then 1 else 0
def along (w : V) : V := fun i => w i / Real.sqrt (dot w w)
def body (m κ : ℝ) (x : Triad) : Source := (m,κ • axial x)

theorem dot_axial (x : Triad) : dot (axial x) (axial x) = axialSq x := by
  norm_num [dot,axial,axialSq]
  ring

theorem orientations :
    let w := axial endpoint
    dot zAxis zAxis = 1 ∧ dot zAxis w = 0 ∧ dot (along w) (along w) = 1 ∧
      dot (along w) w ^ 2 = dot w w := by
  let w := axial endpoint
  have hp : 0 < dot w w := by rw [show w = _ from rfl,dot_axial,exposed.2.2]; norm_num
  have hs := Real.sq_sqrt hp.le
  change dot zAxis zAxis = 1 ∧ dot zAxis w = 0 ∧ dot (along w) (along w) = 1 ∧ _
  refine ⟨by norm_num [dot,zAxis],by norm_num [dot,zAxis,w,axial],?_,?_⟩
  · have e : dot (along w) (along w) = dot w w/(Real.sqrt (dot w w))^2 := by
      simp only [dot,along]
      ring
    rw [e,hs,div_self hp.ne']
  · have e : dot (along w) w = dot w w / Real.sqrt (dot w w) := by
      simp only [dot,along]
      ring
    change dot (along w) w ^ 2 = dot w w
    rw [e,div_pow,hs,pow_two,mul_div_cancel_right₀ _ hp.ne']

theorem identical_pair (G C r m κ : ℝ) (n : V) (x : Triad) :
    energy G C r n (body m κ x) (body m κ x) =
    Work.gravity G r m m + C/r^3 * κ^2 * (axialSq x - 3*dot n (axial x)^2) := by
  rw [← dot_axial]
  simp only [energy,body,dot,Pi.smul_apply,smul_eq_mul]
  ring

def changeAt (G C r m m' κ : ℝ) (n : V) :=
  energy G C r n (body m' κ endpoint) (body m' κ endpoint) -
  energy G C r n (body m κ input) (body m κ input)

theorem angular_difference (G C r m m' κ : ℝ) :
    changeAt G C r m m' κ zAxis - changeAt G C r m m' κ (along (axial endpoint)) =
      3*C/r^3 * κ^2 * axialSq endpoint := by
  have h : axial input = 0 := by funext i; simp [axial,silent.1,silent.2.1]
  unfold changeAt
  rw [identical_pair,identical_pair,identical_pair,identical_pair,
    orientations.2.1,orientations.2.2.2,dot_axial,h]
  simp only [dot,Pi.zero_apply]
  ring

theorem no_common_correction (G m m' K : ℝ) {C r κ : ℝ}
    (hc : 0 < C) (hr : 0 < r) (hk : κ ≠ 0) :
    ¬ (K + changeAt G C r m m' κ zAxis = 0 ∧
      K + changeAt G C r m m' κ (along (axial endpoint)) = 0) := by
  have hp : 0 < 3*C/r^3 * κ^2 * axialSq endpoint := by rw [exposed.2.2]; positivity
  rintro ⟨h₁,h₂⟩
  linarith [angular_difference G C r m m' κ]

end TriOctagon.Magnetic
