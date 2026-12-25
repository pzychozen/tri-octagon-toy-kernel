module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Uniform continuation of validated roots. The normalized box S
can use different chart maps and different weights at each patch. -/
@[expose] public section
noncomputable section
namespace TriOctagon.BranchPatches
open Set Filter Topology
open scoped NNReal

variable {S E : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S] [TopologicalSpace E]
def node (i : ℕ) : ℝ := (i:ℝ)/25600
def interval (i : ℕ) := Icc (node i) (node (i+1))

structure Patch (S E : Type*) [MetricSpace S] [TopologicalSpace E]
    (R : ℝ → E → Prop) (i : ℕ) where
  T : ℝ → S → S
  q : ℝ≥0
  contraction : ∀ μ ∈ interval i, ContractingWith q (T μ)
  varies : ∀ x, ContinuousOn (fun μ => T μ x) (interval i)
  decode : S → E
  chart : Continuous decode
  zero : ∀ μ ∈ interval i, ∀ x, T μ x = x ↔ R μ (decode x)

variable {R : ℝ → E → Prop} {i : ℕ}

def Patch.root (p : Patch S E R i) (μ : ℝ) : S := by
  classical
  exact if h : μ ∈ interval i then ContractingWith.fixedPoint (p.T μ) (p.contraction μ h)
    else Classical.choice (inferInstance : Nonempty S)

def Patch.point (p : Patch S E R i) (μ : ℝ) := p.decode (p.root μ)

theorem Patch.isRoot (p : Patch S E R i) (μ : ℝ) (h : μ ∈ interval i) :
    p.T μ (p.root μ) = p.root μ := by
  rw [root,dite_eq_left h]
  exact (p.contraction μ h).fixedPoint_isFixedPt

theorem Patch.identify (p : Patch S E R i) (μ : ℝ) (h : μ ∈ interval i) (x : E)
    (hd : x ∈ range p.decode) (hr : R μ x) : x = p.point μ := by
  obtain ⟨s,rfl⟩ := hd
  exact congrArg p.decode ((p.contraction μ h).fixedPoint_unique'
    ((p.zero μ h s).mpr hr) (p.isRoot μ h))

theorem Patch.continuous (p : Patch S E R i) : ContinuousOn p.point (interval i) := by
  apply p.chart.comp_continuousOn (f := p.root)
  intro μ h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hp := (p.contraction μ h).one_sub_K_pos
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (p.varies (p.root μ) μ h)
    (ε*(1-p.q)) (mul_pos hε hp)
  refine ⟨δ,hδ,fun t ht hd => ?_⟩
  have hb := (p.contraction t ht).dist_le_of_fixedPoint (p.root μ) (p.isRoot t ht)
  have hc := hh ht hd
  rw [p.isRoot μ h,dist_comm] at hc
  rw [dist_comm]
  exact hb.trans_lt ((div_lt_iff₀ hp).mpr hc)

/-- The connector can operate on a different scale from either patch.
It needs no self-map test. -/
structure Connector (R : ℝ → E → Prop) (μ : ℝ) (A B : Set E) where
  T : E → E
  d : E → E → ℝ
  positive : ∀ x y, x ≠ y → 0 < d x y
  fixed : ∀ x ∈ A ∪ B, R μ x → T x = x
  bound : ∀ x ∈ A, ∀ y ∈ B, d (T x) (T y) ≤ 583/1000*d x y

omit [TopologicalSpace E] in
theorem Connector.equal {A B : Set E} {μ : ℝ} (C : Connector R μ A B)
    {x y : E} (hx : x ∈ A) (hy : y ∈ B) (rx : R μ x) (ry : R μ y) : x = y := by
  have h := C.bound x hx y hy
  rw [C.fixed x (Or.inl hx) rx,C.fixed y (Or.inr hy) ry] at h
  by_contra hn
  linarith [C.positive x y hn]

theorem node_mono : Monotone node := by
  intro i j h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem right_node (i : ℕ) : node (i+1) ∈ interval i := ⟨node_mono (by omega),le_rfl⟩

theorem left_node (i : ℕ) : node i ∈ interval i := ⟨le_rfl,node_mono (by omega)⟩

variable (P : (j : Fin 128) → Patch S E R j.val)
    (C : ∀ j : ℕ, ∀ hj : j+1 < 128, Connector R (node (j+1))
      (range (P ⟨j,by omega⟩).decode) (range (P ⟨j+1,hj⟩).decode))

include C in
theorem adjacent (j : ℕ) (hj : j+1 < 128) :
    (P ⟨j,by omega⟩).point (node (j+1)) = (P ⟨j+1,hj⟩).point (node (j+1)) := by
  let a := P ⟨j,by omega⟩
  let b := P ⟨j+1,hj⟩
  exact (C j hj).equal ⟨a.root _,rfl⟩ ⟨b.root _,rfl⟩
    ((a.zero _ (right_node j) _).mp (a.isRoot _ (right_node j)))
    ((b.zero _ (left_node (j+1)) _).mp (b.isRoot _ (left_node (j+1))))

include C in
theorem glue (n : ℕ) (hn : n < 128) :
    ∃ f : ℝ → E, ContinuousOn f (Icc 0 (node (n+1))) ∧
      (∀ μ ∈ Icc 0 (node (n+1)), R μ (f μ)) ∧
      f 0 = (P 0).point 0 ∧ f (node (n+1)) = (P ⟨n,hn⟩).point (node (n+1)) := by
  have hb {j : ℕ} (hj : j < 128) (μ : ℝ) (h : μ ∈ interval j) :
      R μ ((P ⟨j,hj⟩).point μ) :=
    ((P ⟨j,hj⟩).zero μ h _).mp ((P ⟨j,hj⟩).isRoot _ h)
  induction n with
  | zero =>
    have hz : Icc 0 (node 1) = interval 0 := by norm_num [interval,node]
    rw [hz]
    exact ⟨(P 0).point,(P 0).continuous,hb (by decide),rfl,rfl⟩
  | succ n ih =>
    obtain ⟨f,hf,hz,hl,hr⟩ := ih (by omega)
    let a := node (n+1)
    let g := (P ⟨n+1,hn⟩).point
    let w (μ : ℝ) := if μ ≤ a then f μ else g μ
    have ha : 0 ≤ a := by unfold a node; positivity
    have he : f a = g a := hr.trans (adjacent P C n hn)
    have hw : EqOn w f (Icc 0 a) := fun _ h => ite_eq_left h.2
    have hv : EqOn w g (interval (n+1)) := by
      intro μ h
      rcases h.1.eq_or_lt with rfl|hlt
      · exact (ite_eq_left le_rfl).trans he
      · exact ite_eq_right (not_le.mpr hlt)
    have hh : Icc 0 a ∪ interval (n+1) = Icc 0 (node (n+1+1)) :=
      Icc_union_Icc_eq_Icc ha (node_mono (by omega))
    rw [← hh]
    refine ⟨w,(hf.congr hw).union_of_isClosed ((P ⟨n+1,hn⟩).continuous.congr hv)
      isClosed_Icc isClosed_Icc,?_,(hw ⟨le_rfl,ha⟩).trans hl,hv (right_node (n+1))⟩
    rintro μ (h|h)
    · rw [hw h]; exact hz μ h
    · rw [hv h]; exact hb hn μ h

include C in
theorem connection (a b : E)
    (ha : a ∈ range (P 0).decode) (ra : R 0 a)
    (hb : b ∈ range (P 127).decode) (rb : R (1/200) b) :
    ∃ f : ℝ → E, ContinuousOn f (Icc 0 (1/200)) ∧
      (∀ μ ∈ Icc 0 (1/200), R μ (f μ)) ∧ f 0 = a ∧ f (1/200) = b := by
  obtain ⟨f,hf,hz,h₀,h₁⟩ := glue P C 127 (by decide)
  have h : node (127+1) = 1/200 := by norm_num [node]
  rw [h] at hf hz h₁
  exact ⟨f,hf,hz,h₀.trans ((P 0).identify _ (by norm_num [interval,node]) a ha ra).symm,
    h₁.trans ((P 127).identify _ (by norm_num [interval,node]) b hb rb).symm⟩

end TriOctagon.BranchPatches
