module

public import TriOctagon.ABCRegular
public import TriOctagon.ABCFull
public import TriOctagon.ABCDivide
public import TriOctagon.ABCImplicitLocal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A local, five-coordinate exchange solution without patch data.
The signed parameter is the projection itself. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open scoped ContDiff

variable {u : U} {s : ℝ → V}

theorem extended_smooth (hu : Host u) (fx : FlipJet.Mu u u = u) (y : V) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V => extended u p.1 p.2) (0,y) := by
  apply contDiffAt_pi.mpr
  intro i
  apply smooth_divide_parametric (power i) (numerator_smooth hu fx y i)
    (dense_corrections u) (limiting_continuous u i)
  refine Eventually.of_forall fun z hz => ?_
  obtain ⟨v,hv⟩ := hz
  exact full_limit hu fx z v hv i

structure Germ (u : U) (s : ℝ → V) : Prop where
  base : s 0 = m2 u
  smooth : ContDiffAt ℝ ∞ s 0
  root : ∀ᶠ a in 𝓝 (0:ℝ), extended u a (s a) = 0
  unique : ∀ᶠ p in 𝓝 ((0:ℝ),m2 u), extended u p.1 p.2 = 0 → s p.1 = p.2

theorem start (hu : Host u) (fx : FlipJet.Mu u u = u) : ∃ s, Germ u s := by
  obtain ⟨s,hs,hd,hr,hq⟩ := germ_ift_of_order hu (extended_zero u) (by simp)
    (extended_smooth hu fx (m2 u))
  exact ⟨s,hs,hd,hr,hq⟩

def stateAt (u : U) (s : ℝ → V) (a : ℝ) := arcAt u a (s a)
def load (s : ℝ → V) (a : ℝ) := a^2 * ν (s a)
def dial (s : ℝ → V) (a : ℝ) := a * Real.sqrt (ν (s a))

theorem state_origin (u : U) (s : ℝ → V) : stateAt u s 0 = 0 := by
  funext i
  fin_cases i <;> norm_num [stateAt,arcAt]

theorem Germ.smooth_state (hs : Germ u s) : ContDiffAt ℝ ∞ (stateAt u s) 0 :=
  ((arc_smooth u).of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt.comp
    (0:ℝ) (contDiffAt_id.prodMk hs.smooth)

theorem Germ.smooth_nu (hs : Germ u s) : ContDiffAt ℝ ∞ (fun a => ν (s a)) 0 :=
  (contDiffAt_pi.mp hs.smooth 4).mul contDiffAt_const

theorem Germ.smooth_load (hs : Germ u s) : ContDiffAt ℝ ∞ (load s) 0 :=
  (contDiffAt_id.pow 2).mul hs.smooth_nu

theorem Germ.live_nu (hs : Germ u s) (hu : Host u) :
    ∀ᶠ a in 𝓝 (0:ℝ), 0 < ν (s a) :=
  hs.smooth_nu.continuousAt.eventually (lt_mem_nhds (by dsimp; rw [hs.base]; exact centre_nu hu))

theorem Germ.exchange (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝 (0:ℝ), BranchChart.q (model u (load s a)) (stateAt u s a) =
      reflect (stateAt u s a) := by
  have he : ∀ᶠ a in 𝓝[≠] (0:ℝ), BranchChart.q (model u (load s a)) (stateAt u s a) =
      reflect (stateAt u s a) := by
    filter_upwards [hs.root.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha hz
    exact (extended_iff u hz _).mp ha
  have hq : ContinuousAt (M2Series.joint u) (load s 0,stateAt u s 0) := by
    rw [state_origin,show load s 0 = 0 by simp [load]]
    exact (M2Series.joint_analytic hu fx).continuousAt
  have hh := hq.tendsto.comp (hs.smooth_load.continuousAt.tendsto.prodMk_nhds hs.smooth_state.continuousAt.tendsto)
  have hr := reflect.continuous.continuousAt.comp hs.smooth_state.continuousAt
  have hz := tendsto_nhds_unique_of_eventuallyEq
    (hh.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))) (hr.tendsto.mono_left nhdsWithin_le_nhds) he
  exact eventually_nhdsWithin_iff.mp he |>.mono fun a ha => by
    by_cases h : a = 0
    · subst a; exact hz
    · exact ha h

end TriOctagon.ABC
