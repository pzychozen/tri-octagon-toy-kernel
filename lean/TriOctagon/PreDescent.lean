module

public import TriOctagon.NPC

/-!
# The prestage part of finite-domain native descent

The proof uses an exact finite difference of the quartic and the graph
quadratic. The two endpoint radius estimates suffice.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings

private def prod (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im
private def wellTerm (k : ℝ) (z : ℂ) := (‖z‖^2)^2 / 4 - k * ‖z‖^2 / 2

private theorem norm_difference (x y : ℂ) :
    ‖y‖^2 - ‖x‖^2 = 2 * prod x (y-x) + ‖y-x‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,prod,Complex.sub_re,Complex.sub_im]
  ring

private theorem well_change (k : ℝ) (x y : ℂ) :
    1/10 * (wellTerm k y - wellTerm k x) =
    (‖x‖^2-k)/10 * prod x (y-x) +
      1/40 * ((‖y‖^2-‖x‖^2)^2 + 2*(‖x‖^2-k)*‖y-x‖^2) := by
  unfold wellTerm
  linear_combination (‖x‖^2-k)/20 * norm_difference x y

private theorem remainder {k : ℝ} {x y : ℂ}
    (hk : 999/1000 ≤ k) (hx : ‖x‖ ≤ 11/10) (hy : ‖y‖ ≤ 11/10) :
    1/40 * ((‖y‖^2-‖x‖^2)^2 + 2*(‖x‖^2-k)*‖y-x‖^2) ≤ 2631/20000 * ‖y-x‖^2 := by
  have ha : |‖y‖^2 - ‖x‖^2| ≤ (11/5)*‖y-x‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖y‖+‖x‖ by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le y x) (abs_nonneg _) (by norm_num)
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  have hc : ‖x‖^2 - k ≤ 211/1000 := by nlinarith [norm_nonneg x]
  have hd := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y-x‖)
  linarith only [hb,hd]

private theorem increment_dot (x : Tri) (i : Site) :
    (‖x i‖^2-phaseWells i)/10 * prod (x i) (stage x i-x i) -
      1/60 * prod (lap x i) (stage x i-x i) = -‖stage x i - x i‖^2 := by
  let b := stage x i - x i
  have he : b = ((phaseWells i - ‖x i‖^2 : ℝ):ℂ)/10 * x i + (lap x i)/60 := by
    unfold b stage pre
    push_cast
    ring
  calc
    _ = -prod (((phaseWells i - ‖x i‖^2 : ℝ):ℂ)/10 * x i + (lap x i)/60) (stage x i-x i) := by
      simp [prod,div_eq_mul_inv,-Complex.ofReal_sub,-Complex.ofReal_pow]
      ring
    _ = _ := by rw [← he,← Complex.normSq_eq_norm_sq]; rfl

private theorem site_estimate {x : Tri} (hx : Admitted x) (i : Site) :
    1/10 * (wellTerm (phaseWells i) (stage x i) - wellTerm (phaseWells i) (x i)) -
      1/60 * prod (lap x i) (stage x i-x i) + 1/40 * ‖stage x i - x i‖^2 ≤
      -(16869/20000)*‖stage x i-x i‖^2 := by
  rw [well_change]
  linarith only [increment_dot x i,
    remainder (phaseWells_bounds i).1 (amplitude hx i).2 (stage_bounds hx i).2]

private def graphTerm (x : Tri) := edge x 0 1 + edge x 0 2 + edge x 1 2

set_option maxHeartbeats 1000000 in
private theorem graph_change (x y : Tri) :
    graphTerm y - graphTerm x =
      -2 * (∑ i, prod (lap x i) (y i-x i)) + 3 * (∑ i, ‖y i-x i‖^2) -
      ‖∑ i, (y i-x i)‖^2 := by
  have hu : (Finset.univ : Finset Site) = {0,1,2} := by decide
  have h₁ : (0 : Site) ∉ ({1,2} : Finset Site) := by decide
  have h₂ : (1 : Site) ∉ ({2} : Finset Site) := by decide
  have ha : (0 : Site)-1 = 2 := by decide
  have hb : (1 : Site)+1 = 2 := by decide
  have hc : (2 : Site)-1 = 1 := by decide
  have hd : (2 : Site)+1 = 0 := by decide
  simp only [hu,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton,graphTerm,
    edge,prod,lap,ha,hb,hc,hd,sub_self,zero_add,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem pre_decrease {x : Tri} (hx : Admitted x) :
    potential (stage x) - potential x ≤ -(16869/20000)*prestageSq x := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => site_estimate hx i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  have hg := graph_change x (stage x)
  unfold wellTerm at h
  unfold graphTerm at hg
  unfold potential energy intensities prestageSq
  linarith only [h,hg,sq_nonneg ‖∑ i, (stage x i-x i)‖]

end TriOctagon.NPC
