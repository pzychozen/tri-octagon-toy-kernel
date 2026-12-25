module

public import TriOctagon.D1Domain

/-! A reflection in the normalized D1 chart also conjugates the local
oscillators. The gauge is preserved without inserting a new phase rule. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped ComplexConjugate

def swap (c : Site) (x : Vec) : Vec := fun i => x (c-i)
def reverse (c : Site) (u : Tri) : Tri := fun i => conj (u (c-i))
def mirror (c : Site) (y : Unknown) : Unknown := (reverse c y.1,-y.2)

theorem swap_norm (c : Site) (x : Vec) : ‖swap c x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => norm_le_pi_norm x (c-i)

theorem mirror_norm (c : Site) (y : Unknown) : ‖mirror c y‖ ≤ ‖y‖ := by
  simp only [Prod.norm_def,mirror,norm_neg]
  apply max_le_max _ le_rfl
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [reverse,RCLike.norm_conj]
  exact norm_le_pi_norm _ _

theorem E_neg (h t : ℝ) : E h (-t) = conj (E h t) := by
  by_cases hz : h = 0
  · simp [hz]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz)
  rw [E_mul,show (h:ℂ)*conj (E h t) = conj ((h:ℂ)*E h t) by simp,E_mul]
  simp [factor,← Complex.exp_conj]

theorem w_mirror (c : Site) (y : Unknown) : w (mirror c y) = reverse c (w y) := by
  funext i; simp [w,mirror,reverse]

theorem amp_swap (c : Site) (x : Vec) (u : Tri) (i : Site) :
    amp (swap c x) (reverse c u) i = conj (amp x u (c-i)) := by
  simp [amp,swap,reverse,map_ofNat,show c-(i+1) = c-i-1 by abel,show c-(i-1) = c-i+1 by abel]
  ring

theorem stage_swap (h : ℝ) (c : Site) (x : Vec) (u : Tri) :
    stage h (swap c x) (reverse c u) = reverse c (stage h x u) := by
  funext i
  rw [stage,amp_swap]
  simp [reverse,stage]

theorem triple_conj (a b : ℂ) : triple (conj a) (conj b) = -triple a b := by
  simp [triple,sine]
  ring

theorem dose_reverse (c : Site) (u : Tri) (i : Site) :
    dose (reverse c u) i = -dose u (c-i) := by
  simp only [dose,reverse,triple_conj,show c-(i+1) = c-i-1 by abel,
    show c-(i-1) = c-i+1 by abel]
  ring

theorem residual_swap (h : ℝ) (c : Site) (x : Vec) (y : Unknown) :
    residual (h,swap c x) (mirror c y) = mirror c (residual (h,x) y) := by
  refine Prod.ext (funext ?_) ?_
  · intro i
    simp only [residual,w_mirror,stage_swap,amp_swap,dose_reverse]
    rw [show (mirror c y).2 = -y.2 from rfl,show -dose (stage h x (w y)) (c-i) - -y.2 =
      -(dose (stage h x (w y)) (c-i)-y.2) by ring,E_neg]
    simp only [mirror,reverse,map_add,map_mul]
  · let e : Equiv.Perm Site := ⟨fun i => c-i,fun i => c-i,sub_sub_cancel c,sub_sub_cancel c⟩
    have he := Equiv.sum_comp e (fun i => (y.1 i).im)
    simp only [residual,mirror,reverse,Complex.conj_im,Finset.sum_neg_distrib]
    change -(∑ i, (y.1 (e i)).im)/3 = _
    rw [he,neg_div]

def rate (y : Param → Unknown) (h : ℝ) (x : Vec) := (y (h,x)).2

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown}
theorem branch_swap (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH)
    {x : Vec} (hx : ‖x‖ < δ) (c : Site) : y (h,swap c x) = mirror c (y (h,x)) := by
  obtain ⟨_,hu,hr,_,_⟩ := hf.selected h hh x hx
  obtain ⟨_,_,_,_,hU⟩ := hf.selected h hh (swap c x) ((swap_norm c x).trans_lt hx)
  apply hU _ ((mirror_norm _ _).trans_lt hu)
  rw [residual_swap,hr]
  ext i <;> simp [mirror,reverse]

theorem alternating (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH)
    {x : Vec} (hx : ‖x‖ < δ) (c : Site) : rate y h (swap c x) = -rate y h x := by
  rw [rate,branch_swap hf hh hx]
  rfl

theorem cyclic (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH)
    {x : Vec} (hx : ‖x‖ < δ) (c : Site) :
    rate y h (fun i => x (i-c)) = rate y h x := by
  have he : (fun i => x (i-c)) = swap c (swap 0 x) := by
    funext i; simp only [swap,zero_sub,neg_sub]
  rw [he,alternating hf hh ((swap_norm _ _).trans_lt hx),alternating hf hh hx,neg_neg]

theorem swap_equal {x : Vec} {i j : Site} (he : x i = x j) (hij : i ≠ j) :
    swap (i+j) x = x := by
  funext k
  have hu : k = i ∨ k = j ∨ i+j-k = k := by
    have ht : ∀ a b c : Site, a ≠ b → c = a ∨ c = b ∨ a+b-c = c := by decide
    exact ht _ _ _ hij
  unfold swap
  rcases hu with rfl|rfl|h
  · rw [add_sub_cancel_left,he]
  · rw [add_sub_cancel_right,he]
  · rw [h]

theorem equal_zero (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH)
    {x : Vec} (hx : ‖x‖ < δ) (he : A x = 0) : rate y h x = 0 := by
  have hu (i j : Site) (hij : i ≠ j) (hk : x i = x j) : rate y h x = 0 := by
    have hs := alternating hf hh hx (i+j)
    rw [swap_equal hk hij] at hs
    linarith
  simp only [A,mul_eq_zero,sub_eq_zero] at he
  rcases he with (he|he)|he
  · exact hu 0 1 (by decide) he
  · exact hu 1 2 (by decide) he
  · exact hu 2 0 (by decide) he

end TriOctagon.D1
