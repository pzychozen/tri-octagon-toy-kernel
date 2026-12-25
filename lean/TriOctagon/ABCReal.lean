module

public import TriOctagon.ABCFrame

/-! Convert the finite integer tests to real sup-norm estimates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip Matrix

def pre (p : Record) := derivative (real p.A)

def Holds (v : Col) (y : V) : Prop := ∀ i, In (v i) (y i * scale)

theorem scale_pos : (0:ℝ) < ((S*scale:ℤ):ℝ) := by norm_num [S,scale]

variable {p : Record} {v : Col} {y : V}

theorem displacement (hv : Holds v y) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ i, (lin p v i:ℝ) ≤ b*((S*scale:ℤ):ℝ)) :
    ‖pre p y‖ ≤ b := by
  have he : Held (fun i _ => v i) scale (fun i _ => y i) := fun i _ => hv i
  have ht := combine (exactQ p.A) he
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ scale_pos
  rw [← abs_of_pos scale_pos,← abs_mul,abs_of_pos scale_pos]
  let L := product (pt p.A) (fun j _ => v j) i 0
  have hi : In L (pre p y i * ((S*scale:ℤ):ℝ)) := ht i 0
  apply le_trans _ (hc i)
  rw [lin,magnitude,Int.cast_max,Int.cast_neg,abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hi.1),hi.2.trans (le_max_right _ _)⟩

theorem Pass.midpoint (hp : Pass p) (h : Holds p.mid y) : ‖pre p y‖ ≤ 1/10000 := by
  refine displacement h (by norm_num) (fun i => ?_)
  have hi : 10000*(lin p p.mid i:ℝ) ≤ ((S*scale:ℤ):ℝ) := by exact_mod_cast (hp.2 i).2.1
  linarith only [hi]

theorem Pass.variation (hp : Pass p) (h : Holds p.slope y) : ‖pre p y‖ ≤ 9650 := by
  refine displacement h (by norm_num) (fun i => ?_)
  exact_mod_cast (hp.2 i).2.2.1

theorem Refined.error {c : Row} (hr : Refined p c v) (h : Holds v y) :
    ‖pre p y‖ ≤ 1/10^8 := by
  refine displacement h (by norm_num) (fun i => ?_)
  have hi : 10^8*(lin p v i:ℝ) ≤ ((S*scale:ℤ):ℝ) := by exact_mod_cast hr.2 i
  linarith only [hi]

theorem Near.distance {s t : Row} (h : Near s t) :
    dist (vector s) (vector t) ≤ 35/100 := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have hi : 100*|(s i:ℝ)-t i| ≤ 35*(denom:ℝ) := by exact_mod_cast h i
  have hd : (0:ℝ) < denom := by norm_num [denom]
  rw [Pi.sub_apply,vector,vector,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hd,
    div_le_iff₀ hd]
  linarith only [hi]

theorem Pass.defect_bound (hp : Pass p) {d : M} (hd : Held p.J scale d) (x : V) :
    ‖(1-real p.A * d) *ᵥ x‖ ≤ 614/1000 * ‖x‖ := by
  have ht : Held (defect p) (S*scale) (1-real p.A * d) := by
    intro i j
    have hu := combine (exactQ p.A) hd i j
    simp only [In,defect,Matrix.sub_apply,Matrix.one_apply,Int.cast_sub,Int.cast_ite,
      Int.cast_zero,sub_mul]
    split <;> simp only [zero_mul,one_mul,sub_le_sub_iff_left] <;> exact ⟨hu.2,hu.1⟩
  refine ht.estimate (by norm_num [S,scale]) (by norm_num) (fun i => ?_) x
  have hi : 1000*(Strip.row (defect p) i:ℝ) ≤ 614*((S*scale:ℤ):ℝ) := by
    exact_mod_cast (hp.2 i).1
  linarith only [hi]

theorem Pass.regular (hp : Pass p) {d : M} (hd : Held p.J scale d) :
    Function.Injective (pre p) ∧ Function.Injective (derivative d) := by
  have hi : Function.Injective (real p.A * d).mulVecLin := by
    intro x y hxy
    have he := hp.defect_bound hd (x-y)
    rw [sub_mulVec,one_mulVec,mulVec_sub,show (real p.A*d) *ᵥ x = (real p.A*d) *ᵥ y from hxy,
      sub_self,sub_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [he]))
  constructor
  · change Function.Injective (real p.A).mulVecLin
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi y
    exact ⟨d *ᵥ x,(mulVec_mulVec x _ _).trans hx⟩
  · intro x y hxy
    apply hi
    change (real p.A * d) *ᵥ x = (real p.A * d) *ᵥ y
    rw [← mulVec_mulVec,← mulVec_mulVec,show d *ᵥ x = d *ᵥ y from hxy]

end TriOctagon.ABC
