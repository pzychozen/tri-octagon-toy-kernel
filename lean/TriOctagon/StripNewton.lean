module

public import TriOctagon.StripGraphProof

/-! Uniform Newton test for the undivided, exchanged quotient equation.
The integer matrix supplies a candidate preconditioner. No inverse is assumed. -/
@[expose] public section
namespace TriOctagon.StripNewton
open Strip StripGraph Matrix

def A : Fin 5 → Fin 5 → ℤ := ![
  ![-2914749606*10^10,-1775465455*10^10,-2236131961*10^10,263547304*10^10,6056866457*10^10],
  ![-1777532634*10^10,-3016577032*10^10,-2302507576*10^10,-551192504*10^10,6311503445*10^10],
  ![-2014883590*10^10,-2070411995*10^10,-3735888069*10^10,-157089947*10^10,7701858637*10^10],
  ![166013524*10^10,-327653174*10^10,-97854242*10^10,-4264169652*10^10,378722155*10^10],
  ![3216252683*10^10,3347979527*10^10,4825065982*10^10,367298162*10^10,-21155030018*10^10]]

def slope : Strip.Box := fun i j =>
  let z := if i = j then T else 0
  ((H i j).1 - z,(H i j).2 - z)
def defectBox : Strip.Box := fun i j =>
  let v := product (pt A) slope i j
  let z := if i = j then S*T else 0
  (z-v.2,z-v.1)

theorem defect_rows : ∀ i, 4 * Strip.row defectBox i ≤ S*T := by decide +kernel

def middle (i : Fin 5) : Boxes.Box := ⟨center i * 10^18,center i * 10^18⟩
def slice (n : Fin 8) : Region :=
  ⟨middle,billion (372475394 + 126*n.val) (372475394 + 126*(n.val+1))⟩

def residue (n : Fin 8) : Strip.Box := fun i _ =>
  let v := (jac (slice n) i).v
  let z := (middle i).lo
  if i.val < 3 then (v.lo-z,v.hi-z) else (-v.hi-z,-v.lo-z)
def offset (n : Fin 8) (i : Fin 5) := product (pt A) (residue n) i 0

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem center_check (n : Fin 8) :
    (∀ i : Site, (rad (slice n) i).ok = true ∧ 0 < (rad (slice n) i).v.lo) ∧
    ∀ i, (jac (slice n) i).ok = true ∧
      10^6 * magnitude (offset n i) ≤ 26 * (S * Boxes.S) := by
  fin_cases n <;> decide +kernel

noncomputable section
def c : V := fun i => (center i:ℝ)/10^12
def r₀ : ℝ := 35 / 10^6

theorem slope_box {d : M} (h : Held D T d) : Held slope T (signedD d - 1) := by
  have hh : Held H T (signedD d) := by
    intro i j
    by_cases hi : i.val < 3
    · simpa only [H,signedD,hi,ite_true] using h i j
    · simp only [H,signedD,hi,ite_false,In,Int.cast_neg,neg_mul,neg_le_neg_iff]
      exact ⟨(h i j).2,(h i j).1⟩
  intro i j
  simp only [In,slope,Matrix.sub_apply,Matrix.one_apply,Int.cast_sub,Int.cast_ite,
    Int.cast_zero,sub_mul]
  split <;> simp only [zero_mul,one_mul,sub_le_sub_iff_right] <;> exact hh i j

theorem defect_box {d : M} (h : Held D T d) :
    Held defectBox (S*T) (1-real A * (signedD d - 1)) := by
  intro i j
  have hh := combine (exactQ A) (slope_box h) i j
  simp only [In,defectBox,Matrix.sub_apply,Matrix.one_apply,Int.cast_sub,Int.cast_ite,
    Int.cast_zero,sub_mul]
  split <;> simp only [zero_mul,one_mul,sub_le_sub_iff_left] <;> exact ⟨hh.2,hh.1⟩

theorem defect_norm {d : M} (h : Held D T d) (x : V) :
    ‖(1-real A * (signedD d - 1)) *ᵥ x‖ ≤ 1/4 * ‖x‖ := by
  refine (defect_box h).estimate (by norm_num [S,T]) (by norm_num) ?_ x
  intro i
  have : 4 * (Strip.row defectBox i:ℝ) ≤ ((S*T:ℤ):ℝ) := by exact_mod_cast defect_rows i
  linarith only [this]

theorem injective {d : M} (h : Held D T d) : Function.Injective (real A).mulVecLin := by
  have hi : Function.Injective ((real A) * (signedD d - 1)).mulVecLin := by
    intro x y hxy
    let P := real A * (signedD d - 1)
    have he := defect_norm h (x-y)
    rw [sub_mulVec,one_mulVec,mulVec_sub,show P *ᵥ x = P *ᵥ y from hxy,sub_self,sub_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [he]))
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi y
  exact ⟨(signedD d - 1) *ᵥ x,(mulVec_mulVec x _ _).trans hx⟩

theorem center_in (i : Fin 5) : Boxes.In (middle i) (c i) := by
  norm_num [Boxes.In,middle,Boxes.S,c]; constructor <;> linarith

theorem chart_in {z : V} (hz : z ∈ Metric.closedBall c r₀) (i : Fin 5) :
    Boxes.In (chart i) (z i) := by
  have hi := (norm_le_pi_norm (z-c) i).trans (show ‖z-c‖ ≤ r₀ by
    rwa [← dist_eq_norm,← Metric.mem_closedBall])
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
  unfold c r₀ at hi
  norm_num [Boxes.In,chart,Boxes.S]
  constructor <;> linarith only [hi.1,hi.2]

theorem cover {l : ℝ} (hl : Boxes.In lam l) : ∃ n : Fin 8, Boxes.In (slice n).L l := by
  norm_num [Boxes.In,lam,billion,Boxes.S] at hl
  rcases le_total (l*10^30) (372475898*10^21) with h|h
  · rcases le_total (l*10^30) (372475646*10^21) with h₁|h₁
    · rcases le_total (l*10^30) (372475520*10^21) with h₂|h₂
      · refine ⟨0,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
      · refine ⟨1,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
    · rcases le_total (l*10^30) (372475772*10^21) with h₂|h₂
      · refine ⟨2,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
      · refine ⟨3,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
  · rcases le_total (l*10^30) (372476150*10^21) with h₁|h₁
    · rcases le_total (l*10^30) (372476024*10^21) with h₂|h₂
      · refine ⟨4,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
      · refine ⟨5,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
    · rcases le_total (l*10^30) (372476276*10^21) with h₂|h₂
      · refine ⟨6,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith
      · refine ⟨7,?_⟩; norm_num [Boxes.In,slice,billion,Boxes.S]; constructor <;> linarith


end
end TriOctagon.StripNewton
