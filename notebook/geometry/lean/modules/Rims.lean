import TwoDials

/-! Geometric extension. Give the two centres a common radius equal to
their separation. Transport the two dials with a common frame. -/
noncomputable section
namespace TriOctagon.Rims
open TwoDials
open scoped ComplexConjugate

theorem chord {w : ℂ} (a : ‖w‖ = 1) (b : ‖w-1‖ = 1) : w^3 = -1 := by
  have s : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq,a]; norm_num
  have t : Complex.normSq (w-1) = 1 := by rw [Complex.normSq_eq_norm_sq,b]; norm_num
  rw [Complex.normSq_sub,s] at t
  simp at t
  have u : w + conj w = 1 := by
    apply Complex.ext <;> simp
    linarith
  have v : w*conj w = 1 := by rw [Complex.mul_conj,s]; simp
  linear_combination w*(w+1)*u - (w+1)*v

/-- An intersection on the two rims would require a multiple of a 60 degree
turn between the two radius vectors. The half-step forbids this. -/
theorem separate {p q r x y : ℂ} (diff : p ≠ q) (scale : ‖r‖ = ‖p-q‖)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (e : x^12 = 1) (m : y^12 = -1) :
    p+r*x ≠ q+r*y := by
  intro hit
  have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr diff)
  have ny : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  have a : ‖x/y‖ = 1 := by rw [norm_div,hx,hy,div_one]
  have d : r*(x-y) = q-p := by linear_combination hit
  have h : ‖x-y‖ = 1 := by
    apply mul_left_cancel₀ ne
    rw [← scale,← norm_mul,d,norm_sub_rev,scale,mul_one]
  have b : ‖x/y-1‖ = 1 := by rw [div_sub_one ny,norm_div,h,hy,div_one]
  have s := chord a b
  have t : (x/y)^12 = 1 := by rw [show 12=3*4 by decide,pow_mul,s]; norm_num
  rw [div_pow,e,m] at t
  norm_num at t

theorem unit_of_mark {x : ℂ} (f : x^12 = 1 ∨ x^12 = -1) : ‖x‖ = 1 := by
  have h : ‖x‖^12 = 1 := by
    rw [← norm_pow]
    rcases f with h|h <;> simp [h]
  exact (pow_left_inj₀ (norm_nonneg x) (by norm_num : (0:ℝ) ≤ 1)
    (by decide : (12:ℕ) ≠ 0)).mp (by simpa using h)

def marks (p r a : ℂ) := (fun x => p + r*x) '' dial a

theorem count {p q r : ℂ} (diff : p ≠ q) (scale : ‖r‖ = ‖p-q‖) :
    (marks p r 1 ∪ marks q r (-1)).ncard = 24 := by
  have nr : r ≠ 0 := norm_ne_zero_iff.mp (by rw [scale]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr diff))
  have inj (u : ℂ) : Function.Injective (fun x => u + r*x) := fun _ _ eq =>
    mul_left_cancel₀ nr (add_left_cancel eq)
  have ds : Disjoint (marks p r 1) (marks q r (-1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact separate diff scale (unit_of_mark (.inl hx)) (unit_of_mark (.inr hy)) hx hy e.symm
  have fin : (dial 1).Finite := Set.finite_of_ncard_pos (by rw [card.1]; decide)
  have fm : (dial (-1)).Finite := by rw [offset]; exact fin.image _
  rw [Set.ncard_union_eq ds (fin.image _) (fm.image _)]
  unfold marks
  rw [Set.ncard_image_of_injective _ (inj p),Set.ncard_image_of_injective _ (inj q),card.1,card.2]

end TriOctagon.Rims
