module

public import TriOctagon.ABCLive
public import TriOctagon.D1Regular

/-! Real analytic regularity of the actual quotient at live sites. The
native argument difference is replaced locally by its trigonometric
triple-angle identity, so an argument cut does not enter the proof. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Alternating BranchChart Filter Topology
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {s : E → ℝ} {x : E → Tri} {u : U} {m : ℝ}

theorem pair_smooth {a b : E → ℂ} (ha : ContDiffAt ℝ ⊤ a p) (hb : ContDiffAt ℝ ⊤ b p)
    (hna : a p ≠ 0) (hnb : b p ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => Native.pair (a y) (b y)) p := by
  have hs : ContDiffAt ℝ ⊤ (fun y => D1.sine (a y) (b y)) p := by
    apply ContDiffAt.div
    · fun_prop
    · exact (ha.norm ℂ hna).mul (hb.norm ℂ hnb)
    · simp [hna,hnb]
  have ht : ContDiffAt ℝ ⊤ (fun y => D1.triple (a y) (b y)) p := by
    unfold D1.triple
    fun_prop
  apply ht.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually_ne hna,hb.continuousAt.eventually_ne hnb]
    with y hy hz using D1.triple_pair hy hz

theorem F_smooth (hs : ContDiffAt ℝ ⊤ s p) (hx : ContDiffAt ℝ ⊤ x p)
    (hl : regular (paper u m (s p)) (x p)) (i : ZMod 3) :
    ContDiffAt ℝ ⊤ (fun y => F (paper u m (s y)) (x y) i) p := by
  let v := fun y => Native.pre (1/20) (1/5) (paper u m 0).k (x y)
  have hv (j : ZMod 3) : ContDiffAt ℝ ⊤ (fun y => v y j) p := by
    simp only [v,Native.pre,Native.lap,← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
    fun_prop
  have hk : ContDiffAt ℝ ⊤ (fun y => Native.kick (paper u m (s y)).l (v y) i) p := by
    refine ContDiffAt.mul (by simp only [paper]; fun_prop) (ContDiffAt.add ?_ ?_)
    · exact pair_smooth (hv i) (hv (i-1)) (hl _) (hl _)
    · exact pair_smooth (hv i) (hv (i+1)) (hl _) (hl _)
  change ContDiffAt ℝ ⊤ (fun y => Native.turn (v y i) (Native.kick (paper u m (s y)).l (v y) i)) p
  unfold Native.turn
  exact (hv i).mul (by fun_prop)

theorem quotient_smooth (hs : ContDiffAt ℝ ⊤ s p) (hx : ContDiffAt ℝ ⊤ x p)
    (hl : regular (paper u m (s p)) (x p))
    (hg : anchor (paper u m (s p)) (F (paper u m (s p)) (x p)) ≠ 0) :
    ContDiffAt ℝ ⊤ (fun y => quotient (paper u m (s y)) (x y)) p := by
  let r := fun y => anchor (paper u m (s y)) (F (paper u m (s y)) (x y))
  have hr : ContDiffAt ℝ ⊤ r p := by
    apply ContDiffAt.sum
    intro i _
    exact ContDiffAt.mul (by simp only [paper]; fun_prop) (F_smooth hs hx hl i)
  have hn := hr.norm ℂ hg
  have hc : ContDiffAt ℝ ⊤ (fun y => (‖r y‖:ℂ)) p := D1.coe_contDiff.contDiffAt.comp p hn
  have hq : ContDiffAt ℝ ⊤ (fun y => r y / (‖r y‖:ℂ)) p := by
    simp only [div_eq_mul_inv]
    exact hr.mul (hc.inv (by simp [r,hg]))
  refine contDiffAt_pi.mpr fun i => ContDiffAt.mul ?_ (F_smooth hs hx hl i)
  exact Complex.conjCLE.contDiff.contDiffAt.comp p hq

theorem smooth_slice (u : U) : ContDiff ℝ ⊤ (slice u) := by
  refine contDiff_pi.mpr fun i => ?_
  have hm : (fun z => slice u z i) = fun z : Strip.V =>
      ((u i + (if i = 0 then z 0 else if i = 1 then z 1 else z 2) : ℝ):ℂ) +
        ((basis u false i * z 3 + basis u true i * z 4 : ℝ):ℂ)*Complex.I := by
    funext z
    apply Complex.ext <;> simp [slice]
  rw [hm]
  split_ifs <;> fun_prop

theorem smooth_proj (u : U) : ContDiff ℝ ⊤ (proj u) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> norm_num [proj,BranchChart.dot] <;> fun_prop

theorem q_smooth {z : E → Strip.V} (hs : ContDiffAt ℝ ⊤ s p) (hz : ContDiffAt ℝ ⊤ z p)
    (he : Exchanged (paper u m (s p)) (slice u (z p))) :
    ContDiffAt ℝ ⊤ (fun y => q (paper u m (s y)) (z y)) p :=
  (smooth_proj u).contDiffAt.comp p (quotient_smooth hs
    ((smooth_slice u).contDiffAt.comp p hz) he.live he.chart)

end TriOctagon.ABC
