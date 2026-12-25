module

public import TriOctagon.Overlap
public import TriOctagon.Graph

/-! TC-03, nearby entrances at the same coefficients. The open terminal set,
strict early turn and finite nonvanishing certificate are inputs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TurnOpen
open Bearings Filter Topology

def turn (x : Native.State 3) : ℝ :=
  (star (Graph.mean (phaseStep x) - Graph.mean x) *
    (Graph.mean (phaseStep (phaseStep x)) - Graph.mean (phaseStep x))).im

/-- At every nonzero complex number, both real components of the unit direction
are continuous, even across a cut of the principal argument. -/
theorem direction {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun a : ℂ => Real.sin a.arg) z ∧
    ContinuousAt (fun a : ℂ => Real.cos a.arg) z := by
  have hn : ContinuousAt (fun a : ℂ => ‖a‖) z := continuousAt_id.norm
  have hs : ContinuousAt (fun a : ℂ => a.im / ‖a‖) z :=
    Complex.continuous_im.continuousAt.div hn (norm_ne_zero_iff.mpr hz)
  have hc : ContinuousAt (fun a : ℂ => a.re / ‖a‖) z :=
    Complex.continuous_re.continuousAt.div hn (norm_ne_zero_iff.mpr hz)
  refine ⟨by simpa only [Complex.sin_arg] using hs, hc.congr_of_eventuallyEq ?_⟩
  filter_upwards [continuousAt_id.eventually_ne hz] with a ha
  exact Complex.cos_arg ha

theorem continuous_pair {X : Type*} [TopologicalSpace X] {x : X} {a b : X → ℂ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hna : a x ≠ 0) (hnb : b x ≠ 0) :
    ContinuousAt (fun y => Native.pair (a y) (b y)) x := by
  obtain ⟨sa,ca⟩ := direction hna
  obtain ⟨sb,cb⟩ := direction hnb
  have hs : ContinuousAt (fun y => Real.sin ((b y).arg - (a y).arg)) x := by
    simp only [Real.sin_sub]
    exact ((sb.comp hb).mul (ca.comp ha)).sub ((cb.comp hb).mul (sa.comp ha))
  simp only [Native.pair, Real.sin_three_mul]
  exact (continuousAt_const.mul hs).sub (continuousAt_const.mul (hs.pow 3))

theorem continuous_pre (i : ZMod 3) :
    Continuous (fun x => Native.pre (1/10) (1/60) phaseWells x i) := by
  unfold Native.pre Native.lap
  fun_prop

theorem continuous_step {x : Native.State 3}
    (h : ∀ i, Native.pre (1/10) (1/60) phaseWells x i ≠ 0) :
    ContinuousAt phaseStep x := by
  rw [continuousAt_pi]
  intro i
  have hp (j : ZMod 3) := continuous_pair (continuous_pre i).continuousAt
    (continuous_pre j).continuousAt (h i) (h j)
  have hk : ContinuousAt (fun y => Native.kick (1/300)
      (Native.pre (1/10) (1/60) phaseWells y) i) x :=
    continuousAt_const.mul ((hp (i-1)).add (hp (i+1)))
  exact (continuous_pre i).continuousAt.mul
    ((Complex.continuous_ofReal.continuousAt.comp hk).mul
      (continuousAt_const (y := Complex.I))).cexp

theorem continuous_path {x : Native.State 3} {N : ℕ}
    (h : ∀ n : ℕ, n < N → ∀ i, Native.pre (1/10) (1/60) phaseWells (phaseStep^[n] x) i ≠ 0)
    (t : ℕ) (ht : t ≤ N) : ContinuousAt (phaseStep^[t]) x := by
  induction t with
  | zero => exact continuousAt_id
  | succ t ih =>
    rw [Function.iterate_succ']
    exact (continuous_step (h t ht)).comp (ih (by omega))

/-- Any strict lower bound on the turn persists locally. This is qualitative
and does not estimate a perturbation radius or vary the map's parameters. -/
theorem neighborhood_above {U : Set (Native.State 3)} (hu : IsOpen U)
    {x : Native.State 3} {b : ℝ} (ht : b < turn x) (he : phaseStep^[50] x ∈ U)
    (h : ∀ n : ℕ, n < 50 → ∀ i, Native.pre (1/10) (1/60) phaseWells (phaseStep^[n] x) i ≠ 0) :
    ∃ V : Set (Native.State 3), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      b < turn y ∧ phaseStep^[50] y ∈ U ∧
      ∀ n : ℕ, n < 50 → ∀ i, Native.pre (1/10) (1/60) phaseWells (phaseStep^[n] y) i ≠ 0 := by
  have hm : Continuous Graph.mean := by unfold Graph.mean Graph.total; fun_prop
  have h1 : ContinuousAt phaseStep x := continuous_path h 1 (by decide)
  have h2 : ContinuousAt (fun y => phaseStep (phaseStep y)) x :=
    continuous_path h 2 (by decide)
  have hm1 := hm.continuousAt.comp h1
  have hm2 := hm.continuousAt.comp h2
  have tc : ContinuousAt turn x := Complex.continuous_im.continuousAt.comp
    ((hm1.sub hm.continuousAt).star.mul (hm2.sub hm1))
  have et : ∀ᶠ y in 𝓝 x, b < turn y := tc.tendsto.eventually (lt_mem_nhds ht)
  have ee := (continuous_path h 50 le_rfl).tendsto.eventually (hu.eventually_mem he)
  have er : ∀ᶠ y in 𝓝 x, ∀ n : Fin 50, ∀ i,
      Native.pre (1/10) (1/60) phaseWells (phaseStep^[n.val] y) i ≠ 0 := by
    rw [eventually_all]
    intro n
    rw [eventually_all]
    intro i
    exact ((continuous_pre i).continuousAt.comp
      (continuous_path h n.val n.isLt.le)).eventually_ne (h n.val n.isLt i)
  obtain ⟨V,hV,hop,hx⟩ := mem_nhds_iff.mp (et.and (ee.and er))
  refine ⟨V,hop,hx,?_⟩
  intro y hy
  obtain ⟨hyt,hye,hyr⟩ := hV hy
  exact ⟨hyt,hye,fun n hn => hyr ⟨n,hn⟩⟩

theorem neighborhood {U : Set (Native.State 3)} (hu : IsOpen U)
    {x : Native.State 3} (ht : 0 < turn x) (he : phaseStep^[50] x ∈ U)
    (h : ∀ n : ℕ, n < 50 → ∀ i, Native.pre (1/10) (1/60) phaseWells (phaseStep^[n] x) i ≠ 0) :
    ∃ V : Set (Native.State 3), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      0 < turn y ∧ phaseStep^[50] y ∈ U ∧
      ∀ n : ℕ, n < 50 → ∀ i, Native.pre (1/10) (1/60) phaseWells (phaseStep^[n] y) i ≠ 0 :=
  neighborhood_above hu ht he h

end TriOctagon.TurnOpen
