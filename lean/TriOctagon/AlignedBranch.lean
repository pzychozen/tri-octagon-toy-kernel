module

public import TriOctagon.MatchedBranches

/-! RD §3. Direct construction of the aligned branch. The displacement uses
the inverse linear operator on the full space, without imposing zero mean. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Metric
open scoped NNReal

def lin (a : Vec) : Vec := fun i => 2*a i/5 + sigma a/30
def rhs (x y : Vec) : Vec := fun i => x i + x i*y i - 3*y i^2 - y i^3

theorem coord (x : Vec) (i : Site) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem lin_bound (a : Vec) : ‖lin a‖ ≤ ‖a‖/2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,lin,sigma,NormalForms.sum3]
  apply abs_le.mpr
  have H (j : Site) := abs_le.mp (coord a j)
  constructor <;> linarith [H i,H 0,H 1,H 2]

theorem rhs_lip {x y z : Vec} (hx : ‖x‖ ≤ 1/10) (hy : ‖y‖ ≤ ‖x‖) (hz : ‖z‖ ≤ ‖x‖) :
    ‖rhs x y - rhs x z‖ ≤ ‖y-z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have ha := abs_le.mp ((coord x i).trans hx)
  have hb := (coord y i).trans (hy.trans hx)
  have hc := (coord z i).trans (hz.trans hx)
  have bound {b c : ℝ} (h : |b| ≤ 1/10) (k : |c| ≤ 1/10) : |b*c| ≤ 1/100 := by
    rw [abs_mul]
    exact (mul_le_mul h k (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ht : |x i - 3*y i - 3*z i - y i*y i - y i*z i - z i*z i| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hc,abs_le.mp (bound hb hb),
      abs_le.mp (bound hb hc),abs_le.mp (bound hc hc)]
  have hf : (rhs x y - rhs x z) i =
      (x i - 3*y i - 3*z i - y i*y i - y i*z i - z i*z i)*((y-z) i) := by
    simp only [rhs,Pi.sub_apply]
    ring
  rw [Real.norm_eq_abs,hf,abs_mul]
  exact (mul_le_mul ht (coord (y-z) i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem branch_root {x : Vec} (hx : ‖x‖ ≤ 1/10) :
    ∃ y, ‖y‖ ≤ ‖x‖ ∧ lin (rhs x y) = y := by
  let f (y : Vec) := lin (rhs x y)
  let B := closedBall (0:Vec) ‖x‖
  have mem (y : Vec) : y ∈ B ↔ ‖y‖ ≤ ‖x‖ := by simp [B]
  have hi : (0:Vec) ∈ B := (mem _).mpr (by simp)
  have initial : ‖f 0‖ ≤ ‖x‖/2 := by
    show ‖lin (rhs x 0)‖ ≤ _
    rw [show rhs x 0 = x by funext i; simp [rhs]]
    exact lin_bound x
  have lip (a b : Vec) (ha : a ∈ B) (hb : b ∈ B) :
      ‖f a - f b‖ ≤ 1/2*‖a - b‖ := by
    have he : f a - f b = lin (rhs x a - rhs x b) := by
      funext i
      simp only [f,lin,sigma,Pi.sub_apply,Finset.sum_sub_distrib]
      ring
    rw [he]
    exact (lin_bound _).trans (by linarith [rhs_lip hx ((mem _).mp ha) ((mem _).mp hb)])
  have maps : Set.MapsTo f B B := by
    intro a ha
    have he := lip a 0 ha hi
    rw [sub_zero] at he
    exact (mem _).mpr (by linarith [norm_sub_norm_le (f a) (f 0),(mem _).mp ha])
  let q : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hc : ContractingWith q (maps.restrict f _ _) := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro a b
    change dist (f a) (f b) ≤ (1/2:ℝ)*dist (a:Vec) (b:Vec)
    simpa only [dist_eq_norm] using lip _ _ a.property b.property
  obtain ⟨a,ha,hfa,_⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete
    maps hi (edist_ne_top _ _)
  exact ⟨a,(mem _).mp ha,hfa⟩

theorem aligned_exists {x : Vec} (hx : ‖x‖ ≤ 1/10) : ∃! r, aligned x r := by
  obtain ⟨y,hy,he⟩ := branch_root hx
  have hs : sigma y = sigma (rhs x y)/2 := by
    have hg := congrArg sigma he
    rw [← hg]
    simp only [sigma,NormalForms.sum3,lin]
    ring
  have hu : sigma (1+y) = 3+sigma y := by
    simp only [sigma,NormalForms.sum3,Pi.add_apply,Pi.one_apply]
    ring
  have hr : aligned x (1+y) := by
    intro i
    rw [hu,Pi.add_apply,Pi.one_apply]
    refine ⟨by linarith [abs_le.mp (coord y i)],?_⟩
    have ht := congrFun he i
    rw [lin, rhs] at ht
    linarith only [hs,ht]
  exact ⟨1+y,hr,fun _ h => aligned_unique h hr⟩

end TriOctagon.ResponseDrift
