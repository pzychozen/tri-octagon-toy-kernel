module

public import TriOctagon.StripNewton
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-! A contraction in the original five quotient coordinates. The preconditioned
map is only a proof of existence and uniqueness, separate from the native evolution. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripNewton
open Strip StripGraph Matrix Alternating Metric Filter Topology
open scoped NNReal

structure Parameters (p : Model) : Prop where
  u : ∀ i, Boxes.In (host i) (p.u i)
  k : ∀ i, Boxes.In (well i) (p.k i)
  l : Boxes.In lam p.l
  ε : Boxes.In onsite p.ε
  g : p.g = 1/5

def domain := closedBall c r₀
theorem center_mem : c ∈ domain := mem_closedBall_self (by norm_num [r₀])
def residual (p : Model) (x : V) := reflect (BranchChart.q p x) - x
def update (p : Model) (x : V) := x - derivative (real A) (residual p x)

variable {p : Model}

theorem Parameters.fullInput (h : Parameters p) {z : V} (hz : z ∈ domain) :
    Input full p z :=
  ⟨h.u,h.k,h.l,h.ε,h.g,chart_in hz,nonsingular.1⟩

theorem Parameters.center_box (h : Parameters p) :
    ∃ n : Fin 8, Held (residue n) Boxes.S (fun i _ => residual p c i) := by
  obtain ⟨n,hn⟩ := cover h.l
  have h₀ : Input (slice n) p c :=
    ⟨h.u,h.k,hn,h.ε,h.g,center_in,(center_check n).1⟩
  refine ⟨n,fun i _ => ?_⟩
  have hh := (h₀.row i ((center_check n).2 i).1).1
  have he : c i * Boxes.S = ((middle i).lo:ℝ) :=
    le_antisymm (center_in i).2 (center_in i).1
  simp only [In,residue,residual,Pi.sub_apply,BranchChart.reflect_coord,sub_mul,he]
  split
  · simp only [Int.cast_sub,sub_le_sub_iff_right]
    exact hh
  · simp only [Int.cast_sub,Int.cast_neg,neg_mul,sub_le_sub_iff_right,neg_le_neg_iff]
    exact ⟨hh.2,hh.1⟩

theorem Parameters.center_bound (h : Parameters p) : dist (update p c) c ≤ 26/10^6 := by
  obtain ⟨n,hn⟩ := h.center_box
  have hh := combine (exactQ A) hn
  rw [dist_eq_norm,update,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  change ‖((real A) *ᵥ residual p c) i‖ ≤ _
  rw [Real.norm_eq_abs]
  have hp : (0:ℝ) < ((S*Boxes.S:ℤ):ℝ) := by norm_num [S,Boxes.S]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul]
  let L := offset n i
  have hi : In L (((real A) *ᵥ residual p c) i * ((S*Boxes.S:ℤ):ℝ)) := hh i 0
  have hk : (10:ℝ)^6 * (magnitude L:ℝ) ≤ 26 * ((S*Boxes.S:ℤ):ℝ) :=
    by exact_mod_cast ((center_check n).2 i).2
  refine le_trans (b := (magnitude L:ℝ)) ?_ ?_
  · rw [magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hi.1),hi.2.trans (le_max_right _ _)⟩
  · rw [abs_of_pos hp]
    linarith only [hk]

theorem reflect_derivative (d : M) (x : V) :
    reflect (derivative d x) = (signedD d) *ᵥ x := by
  funext i
  change (if i.val < 3 then (d *ᵥ x) i else -(d *ᵥ x) i) = _
  by_cases hi : i.val < 3
  · simp [mulVec,dotProduct,signedD,hi]
  · simp [mulVec,dotProduct,signedD,hi,Finset.sum_neg_distrib]

theorem Parameters.update_bound (h : Parameters p) (z : V) (hz : z ∈ domain) :
    DifferentiableAt ℝ (update p) z ∧ ‖fderiv ℝ (update p) z‖ ≤ 1/4 := by
  obtain ⟨d,hd,hb⟩ := (h.fullInput hz).derivative_box
  have hid := hasFDerivAt_id (𝕜 := ℝ) z
  have hg := (reflect.hasFDerivAt.comp z hd).sub hid
  have hn := hid.sub ((derivative (real A)).hasFDerivAt.comp z hg)
  refine ⟨hn.differentiableAt,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [show fderiv ℝ (update p) z = _ from hn.fderiv]
  have he := defect_norm hb x
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,← reflect_derivative] at he
  exact he

theorem Parameters.lip (h : Parameters p) {x y : V} (hx : x ∈ domain) (hy : y ∈ domain) :
    dist (update p x) (update p y) ≤ (1/4) * dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall c r₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h.update_bound z hz).1) (fun z hz => (h.update_bound z hz).2) hy hx

theorem Parameters.self (h : Parameters p) : Set.MapsTo (update p) domain domain := by
  intro x hx
  have hd : dist x c ≤ r₀ := hx
  change dist (update p x) c ≤ r₀
  exact (dist_triangle _ (update p c) _).trans (by
    unfold r₀ at *
    linarith only [hd,h.lip hx center_mem,h.center_bound])

theorem Parameters.fixed_iff (h : Parameters p) (x : V) :
    update p x = x ↔ BranchChart.q p x = reflect x := by
  constructor
  · intro hx
    obtain ⟨d,_,hb⟩ := (h.fullInput center_mem).derivative_box
    have hz : residual p x = 0 := by
      apply injective hb
      rw [map_zero]
      exact sub_eq_self.mp hx
    have ht := congrArg (fun v => reflect v) (sub_eq_zero.mp hz)
    exact (involution _).symm.trans ht
  · intro hx
    simp [update,residual,hx,involution]

theorem Parameters.unique (h : Parameters p) {x y : V} (hx : x ∈ domain) (hy : y ∈ domain)
    (rx : BranchChart.q p x = reflect x) (ry : BranchChart.q p y = reflect y) : x = y := by
  have ht := h.lip hx hy
  rw [(h.fixed_iff _).mpr rx,(h.fixed_iff _).mpr ry] at ht
  exact dist_le_zero.mp (by linarith only [ht])

theorem Parameters.existsUnique (h : Parameters p) :
    ∃! z : V, z ∈ domain ∧ BranchChart.q p z = reflect z := by
  have hc : ContractingWith (1/4 : ℝ≥0) (h.self.restrict (update p) domain domain) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact h.lip x.property y.property
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    h.self hc center_mem (edist_ne_top _ _)
  have he' := (h.fixed_iff _).mp he
  exact ⟨x,⟨hx,he'⟩,fun y hy => h.unique hy.1 hx hy.2 he'⟩

end TriOctagon.StripNewton
