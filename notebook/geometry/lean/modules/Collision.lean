import Confinement

/-! A regular collision for the actual Paper G map. Both input triples
lie strictly within the radius-three coordinate ball. The common
prestage is positive and the inputs are distinct even modulo rotation.
A time-one map admitting a left inverse cannot agree on this pair. -/
noncomputable section
namespace TriOctagon.DiagonalCollision
open Native Readouts Alternating MirrorConfinement

def k₁ : ℝ := 12208964704604097 / 10000000000000000
def m : ℝ := Real.sqrt (8/3)
def n : ℝ := Real.sqrt ((7+k₁)/3)
def entry (s : ℝ) (j : ZMod 3) : ℝ :=
  if j = 0 then m+s else if j = 1 then n-s else 1
def source (s : ℝ) : Triad := fun j => entry s j
def cubic (k r : ℝ) := (8+k-r^2)*r

theorem m_square : 3*m^2=7+1 := by
  rw [m,Real.sq_sqrt (by norm_num)]
  norm_num

theorem n_square : 3*n^2=7+k₁ := by
  rw [n,Real.sq_sqrt (by unfold k₁; positivity)]
  ring

theorem bounds : 1 < m ∧ m < 2 ∧ 1 < n ∧ n < 2 := by
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have a := m_square
  have b := n_square
  have h : 1 < k₁ ∧ k₁ < 2 := by unfold k₁;norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem interior {s : ℝ} (hs : |s| ≤ 1) (j : ZMod 3) :
    0 < entry s j ∧ entry s j < 3 := by
  have a := abs_le.mp hs
  have b := bounds
  unfold entry
  split_ifs <;> constructor <;> linarith

theorem size {s : ℝ} (hs : |s| ≤ 1) (j : ZMod 3) : ‖source s j‖ = entry s j := by
  rw [source,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (interior hs j).1]

theorem small {s : ℝ} (hs : |s| ≤ 1) : inside 3 (source s) := by
  intro j
  rw [size hs j]
  exact (interior hs j).2.le

theorem reflected {k a : ℝ} (h : 3*a^2=7+k) : cubic k (a+1) = cubic k (a-1) := by
  unfold cubic
  linear_combination -2*h

theorem total (s : ℝ) : Graph.total (source s) = ((m+n+1:ℝ) : ℂ) := by
  have hz : (2:ZMod 3) ≠ 0 := by decide
  have ho : (2:ZMod 3) ≠ 1 := by decide
  norm_num [source,entry,Graph.total,hz,ho]

theorem pre_formula (k : Wells 3) (s : ℝ) (j : ZMod 3) :
    pre (1/20) (1/5) k (source s) j =
      (((cubic (k j) (entry s j)+4*(m+n+1))/20 : ℝ) : ℂ) := by
  rw [pre,Graph.lap_total,total,source,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs]
  unfold cubic
  push_cast
  ring

theorem equal_pre (u : Wells 3) (v μ : ℝ) :
    let p := paper u v μ
    pre p.ε p.g p.k (source 1) = pre p.ε p.g p.k (source (-1)) := by
  let k := (paper u v μ).k
  change pre (1/20) (1/5) k (source 1) = pre (1/20) (1/5) k (source (-1))
  funext j
  rw [pre_formula,pre_formula]
  have e : cubic (k j) (entry 1 j) = cubic (k j) (entry (-1) j) := by
    by_cases h : j=0
    · subst j
      simp only [entry,ite_true,← sub_eq_add_neg]
      exact reflected m_square
    by_cases b : j=1
    · subst j
      have hk : k 1 = k₁ := by simp [k,paper,k₁]
      simp [hk,entry]
      exact (reflected n_square).symm
    simp [entry,h,b]
  rw [e]

theorem positive_pre (u : Wells 3) (v μ : ℝ) {s : ℝ} (hs : |s| ≤ 1) (j : ZMod 3) :
    let p := paper u v μ
    0 < (pre p.ε p.g p.k (source s) j).re := by
  let k := (paper u v μ).k
  change 0 < (pre (1/20) (1/5) k (source s) j).re
  rw [pre_formula,Complex.ofReal_re]
  obtain ⟨lo,hi⟩ := interior hs j
  have well : 1 ≤ k j := (well_bounds u v μ j).1
  have b : 0 < 8+k j-(entry s j)^2 := by nlinarith
  have e : 0 < m+n+1 := by linarith only [bounds.1,bounds.2.2.1]
  unfold cubic
  positivity

theorem safe (u : Wells 3) (v μ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    regular (paper u v μ) (source s) := by
  intro j h
  have a := positive_pre u v μ hs j
  dsimp only at a
  rw [h,Complex.zero_re] at a
  exact lt_irrefl _ a

theorem separate (q : ℂ) (hq : ‖q‖ = 1) :
    Symmetry.rotate q (source 1) ≠ source (-1) := by
  intro h
  have a := congrArg (fun z : Triad => ‖z 0‖) h
  change ‖q * source 1 0‖ = ‖source (-1) 0‖ at a
  rw [norm_mul,hq,one_mul,size (by norm_num : |(1:ℝ)| ≤ 1),
    size (by norm_num : |(-1:ℝ)| ≤ 1)] at a
  norm_num [entry] at a

theorem distinct : source 1 ≠ source (-1) := by
  have h : Symmetry.rotate 1 (source 1) = source 1 := by
    funext i; simp [Symmetry.rotate]
  rw [← h]
  exact separate 1 (by simp)

theorem collide (u : Wells 3) (v μ : ℝ) :
    F (paper u v μ) (source 1) = F (paper u v μ) (source (-1)) := by
  exact congrArg (sync (paper u v μ).l) (equal_pre u v μ)

theorem not_injective (u : Wells 3) (v μ : ℝ) :
    ¬ Set.InjOn (F (paper u v μ)) {x | inside 3 x ∧ regular (paper u v μ) x} := by
  intro inj
  apply distinct
  exact inj ⟨small (by norm_num),safe u v μ (by norm_num)⟩
    ⟨small (by norm_num),safe u v μ (by norm_num)⟩ (collide u v μ)

theorem no_flow (u : Wells 3) (v μ : ℝ) (G : ℝ → Triad → Triad)
    (unit : ∀ x, G 0 x = x)
    (law : ∀ a b x, G (a+b) x = G a (G b x))
    (agrees : ∀ x, inside 3 x → regular (paper u v μ) x → G 1 x = F (paper u v μ) x) :
    False := by
  apply not_injective u v μ
  intro x hx y hy e
  rw [← agrees x hx.1 hx.2, ← agrees y hy.1 hy.2] at e
  have f := congrArg (G (-1)) e
  simpa only [← law,neg_add_cancel,unit] using f

#print axioms equal_pre
#print axioms safe
#print axioms not_injective
#print axioms no_flow

end TriOctagon.DiagonalCollision
