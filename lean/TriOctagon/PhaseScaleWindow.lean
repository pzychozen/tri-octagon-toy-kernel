module

public import TriOctagon.PhaseScaleCurry

/-! A common parameter neighborhood and a compact complex seed disk for all finite native angles and their limit. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric

namespace Tube
variable {K U V : Set ℂ} [CompactSpace K]

def Covers (T : Tube g ε φ) (K U : Set ℂ) := ∀ z ∈ U, ∀ x ∈ K, (x,z) ∈ T.domain

variable {T : Tube g ε φ} (H : T.Covers K U)
include H

omit [CompactSpace K] in
theorem Covers.regular (n : ℕ) :
    ∀ z ∈ U, ∀ x ∈ K, ContDiffAt ℂ 1 (value g ε φ n) (x,z) :=
  fun z hz x hx => T.regular (H z hz x hx) n

theorem Covers.parameter (hu : IsOpen U) (n : ℕ) :
    DifferentiableOn ℂ (sectionMap K (value g ε φ n)) U :=
  holomorphic_section hu (H.regular n)

omit [CompactSpace K] in
theorem Covers.seed (w : Window K V) (n : ℕ) (z : ℂ) (hz : z ∈ U) :
    DifferentiableOn ℂ (read (sectionMap K (value g ε φ n) z)) V := by
  intro x hx
  have he : read (sectionMap K (value g ε φ n) z) =ᶠ[𝓝 x] fun y => value g ε φ n (y,z) := by
    filter_upwards [w.opened.eventually_mem hx] with y hy
    rw [read_apply _ (w.sub hy),restriction (H.regular n z hz)]
  have hc : ContDiffAt ℂ 1 (fun y => value g ε φ n (y,z)) x :=
    (H.regular n z hz x (w.sub hx)).comp x (f:=fun y => (y,z)) (by fun_prop)
  exact ((hc.differentiableAt one_ne_zero).congr_of_eventuallyEq he).differentiableWithinAt

omit [CompactSpace K] in
theorem Covers.read_real (n : ℕ) {x z : ℝ} (hx : (x:ℂ) ∈ K) (hz : (z:ℂ) ∈ U) (hn : x ≠ 0) :
    read (sectionMap K (value g ε φ n) z) x = (angle (run g ε φ n x z) φ:ℂ) := by
  rw [read_apply _ hx,restriction (H.regular n _ hz)]
  exact T.real_angle (H _ hz _ hx) hn n

omit [CompactSpace K] in
theorem Covers.agrees (w : Window K V) (ho : IsOpen U) (hu : 0 ∈ U) (n : ℕ) :
    Agrees (sectionMap K (value g ε φ n)) g ε φ n := by
  have hc : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [(hc.eventually (w.opened.eventually_mem w.zero)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hn
  filter_upwards [hc.eventually (ho.eventually_mem hu)] with z hz
  exact H.read_real n (w.sub hx) hz hn

theorem Covers.limit :
    ∃ L : ℂ → C(K,ℂ),
    TendstoUniformlyOn (fun n => sectionMap K (value g ε φ n)) L atTop U := by
  let F := fun n => sectionMap K (value g ε φ n)
  have hm : 0 < T.majorant := mul_pos (mul_pos T.hk T.hk) T.hr
  have h (z : ℂ) (hz : z ∈ U) (n : ℕ) :
      dist (F n z) (F (n+1) z) ≤ T.majorant * T.s^n := by
    apply (ContinuousMap.dist_le (mul_nonneg hm.le (pow_nonneg T.hs.le _))).mpr
    intro x
    simp only [F,restriction (H.regular n _ hz),restriction (H.regular (n+1) _ hz)]
    exact T.increment (H _ hz x x.2) n
  have hv (z : ℂ) : ∃ l : C(K,ℂ), z ∈ U → Tendsto (fun n => F n z) atTop (𝓝 l) := by
    by_cases hz : z ∈ U
    · obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_geometric T.s T.majorant T.h1 (f:=fun n => F n z) (h z hz))
      exact ⟨l,fun _ => hl⟩
    · exact ⟨0,fun hu => False.elim (hz hu)⟩
  choose L hL using hv
  refine ⟨L,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hd
  have hh : Tendsto (fun n : ℕ => T.majorant*T.s^n/(1-T.s)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one T.hs.le T.h1).const_mul T.majorant).div_const
      (1-T.s)
  filter_upwards [hh.eventually (gt_mem_nhds hd)] with n hn z hz
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto T.s T.majorant T.h1 (f:=fun n => F n z)
    (h z hz) (hL _ hz) n).trans_lt hn

end Tube

end TriOctagon.PhaseScale
