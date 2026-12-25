module

public import TriOctagon.ABCReal
public import Mathlib.Analysis.Calculus.MeanValue

/-! A state box with inherited unpreconditioned enclosures. Continuity,
existence, injectivity, uniqueness and all contraction constants are
deduced from the tested arithmetic and these enclosure inputs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip Matrix BranchPatches Metric Set Filter Topology
open scoped NNReal

abbrev Field := ℝ → V → V
def mid (i : ℕ) : ℝ := (node i + node (i+1))/2
def domain (p : Record) := closedBall (center p) 1

structure Estimates (R : Field) (i : ℕ) (p : Record) : Prop where
  valMid : Holds p.mid (R (mid i) (center p))
  param : ∀ μ ∈ interval i, ∃ d, HasDerivWithinAt (fun t => R t (center p)) d (interval i) μ ∧ Holds p.slope d
  state : ∀ μ ∈ interval i, ∀ x ∈ domain p, ∃ d, HasFDerivAt (R μ) (derivative d) x ∧ Held p.J scale d

/-- Continuity only at a zero, with the state fixed there. -/
structure Enclosed (R : Field) (i : ℕ) (p : Record) : Prop extends Estimates R i p where
  atRoot : ∀ μ ∈ interval i, ∀ x ∈ domain p, R μ x = 0 →
    ContinuousWithinAt (fun t => R t x) (interval i) μ

def next (R : Field) (p : Record) (μ : ℝ) (x : V) := x - pre p (R μ x)

theorem mid_mem (i : ℕ) : mid i ∈ interval i := by
  have h := (right_node i).1
  rw [mid]
  constructor <;> linarith

theorem nearby {i : ℕ} {μ : ℝ} (ht : μ ∈ interval i) : ‖μ - mid i‖ ≤ 1/51200 := by
  rw [Real.norm_eq_abs,abs_le,mid]
  have he : node (i+1)-node i = 1/25600 := by rw [node,node,Nat.cast_add,Nat.cast_one]; ring
  constructor <;> linarith only [ht.1,ht.2,he]

variable {R : Field} {p : Record} {i : ℕ} {μ : ℝ}
theorem center_mem (p : Record) : center p ∈ domain p := mem_closedBall_self zero_le_one

theorem motion (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i) :
    dist (next R p μ (center p)) (center p) ≤ 19/100 := by
  let F (t : ℝ) := pre p (R t (center p))
  choose! d hd hv using h.param
  have hu (t : ℝ) (hs : t ∈ interval i) :
      HasDerivWithinAt F (pre p (d t)) (interval i) t :=
    (pre p).hasFDerivAt.comp_hasDerivWithinAt t (hd t hs)
  have hm := (convex_Icc (𝕜 := ℝ) (node i) (node (i+1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hu (fun t hs => hp.variation (hv t hs)) (mid_mem i) ht
  have hz : ‖F (mid i)‖ ≤ 1/10000 := hp.midpoint h.valMid
  rw [dist_eq_norm,next,sub_right_comm,sub_self,zero_sub,norm_neg]
  change ‖F μ‖ ≤ _
  linarith only [hm,hz,nearby ht,norm_le_norm_sub_add (F μ) (F (mid i))]

theorem estimate_lip (hp : Pass p) (h : Estimates R i p) (ht : μ ∈ interval i) {x y : V}
    (hx : x ∈ domain p) (hy : y ∈ domain p) :
    dist (next R p μ x) (next R p μ y) ≤ 614/1000 * dist x y := by
  have hb (z : V) (hz : z ∈ domain p) :
      DifferentiableAt ℝ (next R p μ) z ∧ ‖fderiv ℝ (next R p μ) z‖ ≤ 614/1000 := by
    obtain ⟨d,hd,hh⟩ := h.state _ ht z hz
    have hn := (hasFDerivAt_id (𝕜 := ℝ) z).sub ((pre p).hasFDerivAt.comp z hd)
    refine ⟨hn.differentiableAt,?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    rw [show fderiv ℝ (next R p μ) z = _ from hn.fderiv]
    have he := hp.defect_bound hh v
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at he
    exact he
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2) hy hx

theorem lip (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i) {x y : V}
    (hx : x ∈ domain p) (hy : y ∈ domain p) :
    dist (next R p μ x) (next R p μ y) ≤ 614/1000 * dist x y := by
  exact estimate_lip hp h.toEstimates ht hx hy

theorem interior (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i) {x : V}
    (hx : x ∈ domain p) (hr : R μ x = 0) : dist x (center p) < 1/2 := by
  have he := lip hp h ht hx (center_mem p)
  rw [next,hr,map_zero,sub_zero] at he
  linarith only [he,motion hp h ht,dist_triangle x (next R p μ (center p)) (center p)]

theorem unique (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i) {x y : V}
    (hx : x ∈ domain p) (hy : y ∈ domain p) (hr : R μ x = 0) (hs : R μ y = 0) : x = y := by
  have he := lip hp h ht hx hy
  simp only [next,hr,hs,map_zero,sub_zero] at he
  exact dist_le_zero.mp (by linarith only [he])

theorem exists_inside (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i) :
    ∃ x ∈ domain p, R μ x = 0 := by
  have hm : MapsTo (next R p μ) (domain p) (domain p) := by
    intro x hx
    change dist (next R p μ x) (center p) ≤ 1
    have hd : dist x (center p) ≤ 1 := hx
    linarith only [dist_triangle (next R p μ x) (next R p μ (center p)) (center p),hd,
      lip hp h ht hx (center_mem p),motion hp h ht]
  have hc : ContractingWith (614/1000 : ℝ≥0) (hm.restrict _ _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat]
    exact lip hp h ht x.property y.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc (center_mem p) (edist_ne_top _ _)
  obtain ⟨_,_,hb⟩ := h.state _ ht _ hx
  refine ⟨x,hx,(hp.regular hb).1 ?_⟩
  rw [map_zero]
  exact sub_eq_self.mp he

theorem refine_target (hp : Pass p) (h : Enclosed R i p) (ht : μ ∈ interval i)
    {x : V} (hx : x ∈ domain p) (hr : R μ x = 0) {a : Row} {v : Col}
    (hbox : Refined p a v) (hd : Holds v (R μ (vector a))) :
    dist x (vector a) ≤ 3/10^8 := by
  have ha : vector a ∈ domain p := by
    change dist (vector a) (vector p.c) ≤ 1
    rw [dist_comm]; exact (Near.distance hbox.1).trans (by norm_num)
  have he := lip hp h ht hx ha
  rw [next,hr,map_zero,sub_zero] at he
  have hv : dist (next R p μ (vector a)) (vector a) ≤ 1/10^8 := by
    rw [dist_eq_norm,next,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hbox.error hd
  linarith only [he,hv,dist_triangle x (next R p μ (vector a)) (vector a)]

end TriOctagon.ABC
