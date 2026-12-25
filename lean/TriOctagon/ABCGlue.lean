module

public import TriOctagon.ABCTests
public import TriOctagon.ABCBox

/-! Join all 128 patches. In radius units the root is less than 1/2
from its own center. Its neighbor's center is at most 0.35 away, so
the point is already in the neighbor's uniqueness region. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip BranchPatches Metric Set Filter Topology

def corridor := Icc (0:ℝ) (1/200)
def Inputs (R : Field) := ∀ i : ℕ, i < 128 → Enclosed R i (record i)
def Graph (R : Field) (f : ℝ → V) := ContinuousOn f corridor ∧
    ∀ i : ℕ, i < 128 → ∀ μ ∈ interval i, f μ ∈ domain (record i) ∧ R μ (f μ) = 0

theorem final_node : node 128 = 1/200 := by norm_num [node]

theorem node_le {i j : ℕ} (h : node i ≤ node j) : i ≤ j := by
  unfold node at h
  exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<25600)).mp h

theorem neighbor {i j : ℕ} (hi : i < 128) (hj : j < 128) {μ : ℝ}
    (hs : μ ∈ interval i) (ht : μ ∈ interval j) :
    dist (center (record i)) (center (record j)) ≤ 35/100 := by
  have hu := node_le (hs.1.trans ht.2)
  have hv := node_le (ht.1.trans hs.2)
  rcases (show i = j ∨ j = i+1 ∨ i = j+1 by omega) with rfl | rfl | rfl
  · norm_num
  · exact Near.distance (adjacent ⟨i,by omega⟩)
  · rw [dist_comm]; exact Near.distance (adjacent ⟨j,by omega⟩)

theorem union_step (n : ℕ) :
    Icc 0 (node n) ∪ interval n = Icc 0 (node (n+1)) :=
  Icc_union_Icc_eq_Icc (by unfold node; positivity) (right_node n).1

theorem covered {μ : ℝ} (ht : μ ∈ corridor) : ∃ i : ℕ, i < 128 ∧ μ ∈ interval i := by
  have hc (n : ℕ) (hs : μ ∈ Icc 0 (node (n+1))) : ∃ i, i < n+1 ∧ μ ∈ interval i := by
    induction n with
    | zero => exact ⟨0,by decide,by simpa only [interval,show node 0=0 by norm_num [node]] using hs⟩
    | succ n ih =>
      rw [← union_step] at hs
      rcases hs with ha|ha
      · obtain ⟨i,hi,he⟩ := ih ha
        exact ⟨i,by omega,he⟩
      · exact ⟨n+1,by omega,ha⟩
  exact hc 127 (by change μ ∈ Icc 0 (node 128); rwa [final_node])

theorem within {i : ℕ} (hi : i < 128) {μ : ℝ} (ht : μ ∈ interval i) : μ ∈ corridor := by
  refine ⟨le_trans ?_ ht.1,ht.2.trans ?_⟩
  · unfold node; positivity
  rw [← final_node]; apply node_mono; omega

variable {R : Field} {f : ℝ → V} {i : ℕ} {μ : ℝ}

theorem patch_values (h : Inputs R) (μ : ℝ) :
    ∃ x, ∀ i : ℕ, i < 128 → μ ∈ interval i → x ∈ domain (record i) ∧ R μ x = 0 := by
  by_cases ht : μ ∈ corridor
  · obtain ⟨j,hj,hs⟩ := covered ht
    obtain ⟨x,hx,hr⟩ := exists_inside (pass ⟨j,hj⟩) (h _ hj) hs
    refine ⟨x,fun i hi hu => ⟨?_,hr⟩⟩
    have he := interior (pass ⟨j,hj⟩) (h _ hj) hs hx hr
    change dist x (center (record i)) ≤ 1
    linarith only [he,neighbor hj hi hs hu,dist_triangle x (center (record j)) (center (record i))]
  · exact ⟨0,fun _ hi hs => (ht (within hi hs)).elim⟩

theorem graph (h : Inputs R) : ∃ f, Graph R f := by
  choose f hf using patch_values h
  refine ⟨f,?_,fun i hi μ ht => hf μ i hi ht⟩
  have hp (i : ℕ) (hi : i < 128) : ContinuousOn f (interval i) := by
    intro μ ht
    obtain ⟨hx,hr⟩ := hf μ i hi ht
    have hc : ContinuousWithinAt (fun t => next R (record i) t (f μ)) (interval i) μ :=
      continuousWithinAt_const.sub ((pre (record i)).continuous.continuousAt.comp_continuousWithinAt
        ((h i hi).atRoot _ ht _ hx hr))
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp hc (ε/3) (by positivity)
    refine ⟨δ,hδ,fun t hs hw => ?_⟩
    obtain ⟨hy,he⟩ := hf t i hi hs
    have hb := lip (pass ⟨i,hi⟩) (h _ hi) hs hy hx
    rw [next,he,map_zero,sub_zero] at hb
    have hu := hd hs hw
    rw [show next R (record i) μ (f μ) = f μ by rw [next,hr,map_zero,sub_zero]] at hu
    linarith only [hu,hb,hε,dist_triangle (f t) (next R (record i) t (f μ)) (f μ)]
  have hc (n : ℕ) (hn : n < 128) : ContinuousOn f (Icc 0 (node (n+1))) := by
    induction n with
    | zero => simpa only [interval,show node 0=0 by norm_num [node]] using hp 0 (by decide)
    | succ n ih =>
      rw [← union_step]
      exact (ih (by omega)).union_of_isClosed (hp _ hn) isClosed_Icc isClosed_Icc
  unfold corridor
  rw [← final_node]
  exact hc 127 (by decide)

theorem graph_unique (h : Inputs R) (hf : Graph R f) {g : ℝ → V} (hg : Graph R g) :
    EqOn f g corridor := by
  intro μ ht
  obtain ⟨i,hi,hu⟩ := covered ht
  obtain ⟨hx,hr⟩ := hf.2 i hi μ hu
  obtain ⟨hy,hs⟩ := hg.2 i hi μ hu
  exact unique (pass ⟨i,hi⟩) (h i hi) hu hx hy hr hs

theorem graph_bounds (hf : Graph R f) (ht : μ ∈ corridor) :
    R μ (f μ) = 0 ∧ 219 ≤ f μ 4 ∧ ‖f μ‖ ≤ 701 := by
  obtain ⟨i,hi,hu⟩ := covered ht
  obtain ⟨hx,hr⟩ := hf.2 i hi μ hu
  have hp := pass ⟨i,hi⟩
  have hd : ‖f μ-center (record i)‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
  have hc : 0 < (denom:ℝ) := by norm_num [denom]
  refine ⟨hr,?_,?_⟩
  · have he := (norm_le_pi_norm _ (4:I)).trans hd
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at he
    have hz : 220 ≤ center (record i) 4 := by
      rw [center,le_div_iff₀ hc]
      exact_mod_cast hp.1
    linarith only [hz,he.1]
  · have he : ‖center (record i)‖ ≤ 700 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro j
      rw [Real.norm_eq_abs,center,abs_div,abs_of_pos hc,div_le_iff₀ hc]
      exact_mod_cast (hp.2 j).2.2.2
    linarith only [hd,he,norm_le_norm_sub_add (f μ) (center (record i))]

end TriOctagon.ABC
