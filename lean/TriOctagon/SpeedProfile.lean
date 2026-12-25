module

public import TriOctagon.Uncross

/-! Per-centre and collective component bounds for the SIM04 damping stage. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

theorem triangle (x y : Vec) : norm (x+y) ≤ norm x + norm y := by
  have he : (∑ i, x i * y i) ≤ norm x * norm y := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nn x) (norm_nn y))
    rw [mul_pow,norm_sq,norm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_sq_le_sq _ (add_nonneg (norm_nn x) (norm_nn y))
  rw [norm_sq,square_change,alignment]
  linarith only [he,norm_sq x,norm_sq y]

theorem norm_sub (x y : Vec) : norm (y-x) = norm (x-y) := by
  unfold norm sq
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply,Pi.sub_apply]; ring

theorem reverse (x y : Vec) : |norm x - norm y| ≤ norm (x-y) := by
  have ha := triangle (x-y) y
  have hb := triangle (y-x) x
  rw [sub_add_cancel] at ha
  rw [sub_add_cancel,norm_sub x y] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem norm_scale (a : ℝ) (x : Vec) : norm (a • x) = |a| * norm x := by
  apply (sq_eq_sq₀ (norm_nn _) (mul_nonneg (abs_nonneg _) (norm_nn _))).mp
  rw [norm_sq,mul_pow,sq_abs,norm_sq,sq,sq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow]

theorem norm_D_profile (x : Vec) : norm (D (profile x)) = norm (D x) := by
  have he := sorted_sum (fun t => d t ^2) (fun i => |x i|)
  unfold norm sq D profile
  congr 1
  rw [he]
  exact Finset.sum_congr rfl fun i _ => by simp [d,div_pow]

private theorem scalar_cost {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (d x - d y)^2 ≤ cost x y := by
  have hy := hx.trans h
  have hu := secant hx h
  have hp : 0 ≤ posD y - posD x :=
    (mul_nonneg (slope_pos hy).le (sub_nonneg.mpr h)).trans hu.1
  have he := pow_le_pow_left₀ hp hu.2 2
  rw [d,d,abs_of_nonneg hx,abs_of_nonneg hy,cost,min_eq_left h]
  unfold posD at he
  linarith only [he]

theorem component_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (d x - d y)^2 ≤ cost x y := by
  rcases le_total x y with h|h
  · exact scalar_cost hx h
  · rw [cost_flip]
    linarith only [scalar_cost hy h]

def kappa (x y : ℝ) := if x*y ≤ 0 then 1 else slope (min |x| |y|)
def signedCost (x y : ℝ) := kappa x y^2 * (x-y)^2
def K (x y : Vec) := Real.sqrt (∑ i, signedCost (x i) (y i))
def P (x y : Vec) := Real.sqrt (paired (profile x) (profile y))

theorem signed_bounds (x y : ℝ) :
    cost |x| |y| ≤ signedCost x y ∧ signedCost x y ≤ (x-y)^2 := by
  have hm := le_min (abs_nonneg x) (abs_nonneg y)
  have hs := slope_le_one hm
  have hp := (slope_pos hm).le
  have he : slope (min |x| |y|) ≤ kappa x y ∧ kappa x y ≤ 1 := by
    unfold kappa
    split <;> simp [hs]
  have hd : (|x|-|y|)^2 ≤ (x-y)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub x y) 2
  exact ⟨mul_le_mul (pow_le_pow_left₀ hp he.1 2) hd (sq_nonneg _) (sq_nonneg _),
    mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (hp.trans he.1) he.2 2)⟩

theorem profile_bound (x y : Vec) : |norm (D x) - norm (D y)| ≤ P x y := by
  rw [← norm_D_profile x,← norm_D_profile y]
  apply (reverse _ _).trans
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => component_bound (profile_nn x i) (profile_nn y i)

theorem dominance (x y : Vec) : P x y ≤ K x y := by
  apply Real.sqrt_le_sqrt
  apply (sorted_cost (x := fun i => |x i|) (y := fun i => |y i|)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).trans
  exact Finset.sum_le_sum fun i _ => (signed_bounds (x i) (y i)).1

theorem component_le (x y : Vec) : K x y ≤ norm (x-y) := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => (signed_bounds (x i) (y i)).2

theorem mean_mono {m : ℕ} {x y : Fin m → ℝ} (h : ∀ i, x i ≤ y i) : mean x ≤ mean y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem abs_mean {m : ℕ} (x : Fin m → ℝ) : |mean x| ≤ mean (fun i => |x i|) := by
  rw [mean,abs_div,abs_of_nonneg (show (0:ℝ) ≤ m by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

abbrev Block := Fin 8 → Vec
def amount (x : Block) := mean fun i => norm (x i)
def difference (x y : Block) := amount x - amount y

theorem short_chain (x y : Block) :
    |difference (D ∘ x) (D ∘ y)| ≤ mean (fun i => P (x i) (y i)) ∧
    mean (fun i => P (x i) (y i)) ≤ mean (fun i => K (x i) (y i)) ∧
    mean (fun i => K (x i) (y i)) ≤ amount (x-y) := by
  refine ⟨?_,mean_mono fun i => dominance _ _,mean_mono fun i => component_le _ _⟩
  have he : difference (D ∘ x) (D ∘ y) = mean (fun i => norm (D (x i)) - norm (D (y i))) := by
    simp [difference,amount,mean,Finset.sum_sub_distrib,sub_div]
  rw [he]
  exact (abs_mean _).trans (mean_mono fun i => profile_bound _ _)

end TriOctagon.Speed
