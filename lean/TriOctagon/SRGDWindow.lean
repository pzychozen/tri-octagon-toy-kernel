module

public import TriOctagon.SRGGram
public import Mathlib.Algebra.Ring.GeomSum

/-!
# A finite test for a fixed positive tail

The comparison of the arithmetic window and the tail window is an
external analytic input. The lag conclusion uses a positive remainder,
with no assumption about its dimension. All lags use raw units.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGDWindow
open Finset TriOctagon.SRGGram

def win (r : ℝ) (m : ℕ) (h : ℕ → ℝ) : ℝ :=
  (1-r^2)*form h m (fun i => r^i)

theorem positive_remainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} {tail h : ℕ → ℝ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (g : Gram v (fun n => h n - tail n)) (m : ℕ) :
    win r m tail ≤ win r m h := by
  have p := positive g m (fun i => r^i)
  simp only [form,mul_sub,sum_sub_distrib] at p
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp p) (by nlinarith)

theorem geometric_budget {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (m : ℕ) :
    (1-r^2)*(∑ i ∈ range m, r^i)^2 ≤ (1+r)/(1-r) := by
  have a : (∑ i ∈ range m, r^i) * (1-r) = 1-r^m := by
    linarith [geom_sum_mul r m]
  have b : 0 ≤ 1-r^m := by rw [←a]; exact mul_nonneg (sum_nonneg fun i _ => pow_nonneg r0 i) (by linarith)
  have c : (1-r^m)^2 ≤ 1 := by nlinarith [pow_nonneg r0 m]
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  calc
    _ = (1+r)*((∑ i ∈ range m, r^i) * (1-r))^2 := by ring
    _ ≤ (1+r)*1 := by rw [a]; exact mul_le_mul_of_nonneg_left c (by positivity)
    _ = _ := mul_one _

theorem finite_budget {r d : ℝ} {m : ℕ} {h a : ℕ → ℝ}
    (r0 : 0 ≤ r) (r1 : r < 1) (hd : 0 ≤ d)
    (approx : ∀ n < m, h n - a n ≤ d) :
    win r m h - win r m a ≤ (1+r)/(1-r) * d := by
  have b : form h m (fun i => r^i) - form a m (fun i => r^i) ≤
      (∑ i ∈ range m, r^i)^2*d := by
    unfold form
    rw [sq,sum_mul_sum]
    simp only [← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    rw [←mul_sub]
    exact mul_le_mul_of_nonneg_left (approx _ (by
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega)) (by positivity)
  unfold win
  rw [← mul_sub]
  apply le_trans (mul_le_mul_of_nonneg_left b (by nlinarith : 0 ≤ 1-r^2))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (geometric_budget r0 r1 m) hd

/-- For a single reciprocal pair this is the multiplier of the
infinite geometric kernel. No assumption of unit modulus is needed. -/
theorem finite_multiplier {K : Type*} [CommRing K] (p q : K) (m : ℕ) :
    ((∑ i ∈ range m, p^i)*(∑ j ∈ range m, q^j)) * ((1-p)*(1-q)) =
      (1-p^m)*(1-q^m) := by
  rw [mul_mul_mul_comm, ←neg_sub p 1, ←neg_sub q 1, mul_neg, mul_neg,
    geom_sum_mul, geom_sum_mul]
  ring

theorem atom_lower {r : ℝ} (r0 : 0 ≤ r) (h : r ≤ 7/500) (c : ℝ) (hc : c ≤ 1) :
    (493/500:ℝ)^2 ≤ 1-2*r*c+r^2 := by
  nlinarith

/-- The exponential factor at 60,000 terms, including off-circle slack. -/
theorem scale_bound {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1-1/14010) :
    u^60000 < 7/500 := by
  have t : (1+1/14010:ℝ)*u ≤ 1 := by linarith
  have a : (1+1/14010:ℝ)^50 ≥ 1+50*(1/14010:ℝ) := by norm_num
  have b : (1+1/14010:ℝ)^1000 ≥ 10738/10000 := by
    rw [show 1000=50*20 by decide,pow_mul]
    exact le_trans (by norm_num : (10738/10000:ℝ) ≤ (1+50*(1/14010:ℝ))^20)
      (pow_le_pow_left₀ (by norm_num) a 20)
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ (1+1/14010:ℝ)*u) t 60000
  rw [one_pow,mul_pow, show 60000=1000*60 by decide, pow_mul (1+1/14010:ℝ)] at w
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) b 60)
    (pow_nonneg lo (1000*60))
  apply lt_of_not_ge
  intro hn
  have z := mul_le_mul_of_nonneg_left hn (by norm_num : 0 ≤ (10738/10000:ℝ)^60)
  have y := z.trans (g.trans w)
  norm_num at y

theorem separation {model target : ℕ → ℝ}
    (tail : 6*(493/500:ℝ)^2*(469/100) ≤ win (27999/28001) 60000 model)
    (arith : win (27999/28001) 60000 target ≤ 6*(1029/1000:ℝ)*(441/100)) :
    ∃ n < 60000, 46/10000000 < model n - target n := by
  by_contra! miss
  have a := finite_budget (by norm_num : (0:ℝ) ≤ 27999/28001) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 46/10000000) miss
  linarith only [a,tail,arith]

theorem fixed_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} {model target tail : ℕ → ℝ}
    (g : Gram v (fun n => model n - tail n))
    (low : 6*(493/500:ℝ)^2*(469/100) ≤ win (27999/28001) 60000 tail)
    (high : win (27999/28001) 60000 target ≤ 6*(1029/1000:ℝ)*(441/100)) :
    ∃ n < 60000, 46/10000000 < model n - target n :=
  separation (low.trans (positive_remainder (by norm_num) (by norm_num) g _)) high

theorem incompatible_prefix {model target : ℕ → ℝ} {n : ℕ} (hn : 30000 ≤ n)
    (tail : 6*(493/500:ℝ)^2*(469/100) ≤ win (27999/28001) 60000 model)
    (arith : win (27999/28001) 60000 target ≤ 6*(1029/1000:ℝ)*(441/100))
    (agreement : ∀ i < 2*n, model i = target i) : False := by
  obtain ⟨i,hi,b⟩ := separation tail arith
  rw [agreement i (by omega)] at b
  linarith

theorem negative_direction {a b c t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (neg : (a + (1-t)*b) + t*c < 0) : a < 0 ∨ b < 0 ∨ c < 0 := by
  by_contra! h
  exact neg.not_ge (add_nonneg (add_nonneg h.1
    (mul_nonneg (sub_nonneg.mpr hu) h.2.1)) (mul_nonneg ht.le h.2.2))

theorem multiplier_bound {u v : ℝ} (hv : 0 ≤ v)
    (hp : u ≤ 7/500) (hq : v ≤ 7/500) :
    1 + 1001/1000*(u+v+u*v) < 1029/1000 := by
  nlinarith only [hp,hq,mul_le_mul hp hq hv (by norm_num)]

theorem scale_slack {u : ℝ} (lo : 0 ≤ u) (hi : u^2 ≤ 1+3/100000000) :
    ((27999/28001)*u)^60000 < 7/500 := by
  apply scale_bound (by positivity)
  nlinarith [sq_nonneg (u-1)]

end TriOctagon.SRGDWindow
