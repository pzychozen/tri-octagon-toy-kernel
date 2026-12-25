module

public import TriOctagon.TubeConclusion

/-! A fixed point of the return map defines a periodic response. For every
fixed offset, all five launches converge to the corresponding response frame. -/
@[expose] public section
namespace TriOctagon.Tube
open ReturnBox ReturnData ReturnSurface Fading Filter Topology
noncomputable section

theorem cartesian : Continuous (fun t : Plane => (⟨t.1,t.2⟩ : ℂ)) := by
  have e : (fun t : Plane => (⟨t.1,t.2⟩ : ℂ)) = fun t => (t.1:ℂ) + t.2 * Complex.I := by
    funext t
    exact Complex.ext (by simp) (by simp)
  rw [e]
  fun_prop

theorem meridian : Continuous mer :=
  cartesian.comp (continuous_snd.prodMk continuous_fst.norm)
theorem magnitude : Continuous Fading.length := meridian.norm

theorem turning : Continuous torque := by
  apply Continuous.prodMk
  · exact cartesian.comp (show Continuous (fun p : Point =>
      (p.1.im^2-p.1.re*p.2,p.2^2-p.1.re*p.1.im)) by fun_prop)
  · change Continuous (fun p : Point => p.1.re^2-p.1.im*p.2)
    fun_prop

theorem shift_continuous (n : ℕ) : Continuous (fun p : Point => p + delta (1/32) p n) := by
  have hh : Continuous (fun p => kick (1/32) p n) := by
    unfold kick
    exact (continuous_const (y:= (1/32:ℝ) * Fading.H (n/10))).smul turning
  have hm : Continuous coefficient := by
    unfold coefficient
    exact continuous_const.min (continuous_const.div₀ (magnitude.add continuous_const) (fun x =>
      ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg (mer x)) (by norm_num))))
  exact continuous_id.add (((hm.comp hh).div_const 10).smul hh)

theorem normalized {z : ℂ} (hz : 0 < ‖z‖) : ContinuousAt dir z := by
  exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
    (by simpa using hz.ne')

theorem smooth_remap {q : Point} (h : 0 < ‖q.1‖) : ContinuousAt remap q := by
  have hm : ContinuousAt (fun p => dir (mer p)) q :=
    (normalized (h.trans_le (radial_le q))).comp meridian.continuousAt
  have hq : ContinuousAt (fun p : Point => dir p.1) q :=
    (normalized h).comp continuous_fst.continuousAt
  have hh : ContinuousAt (fun p => 1+(dir (mer p)).re/2) q :=
    continuousAt_const.add ((Complex.continuous_re.continuousAt.comp hm).div_const 2)
  exact (hh.smul hq).prodMk ((Complex.continuous_im.continuousAt.comp hm).div_const 2)

theorem admissible {p : Point} (hp : On p) (n : ℕ) :
    ContinuousAt (fun x => run x n) p := by
  induction n with
  | zero => exact continuousAt_id
  | succ n ih =>
    have he := (unclipped (surface hp n) (n%800)).2.2.1
    have hr := smooth_remap ((show (0:ℝ) < 1199/2560 by norm_num).trans_le he)
    exact hr.comp (f:=fun x => run x n + delta (1/32) (run x n) (n%800))
      ((shift_continuous (n%800)).continuousAt.comp ih)

theorem advance_blocks (p : Point) (n j : ℕ) :
    run p (800*n+j) = run (run p (800*n)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,run,run,ih,Nat.mul_add_mod]

theorem on_chart {x : Plane} (hx : x ∈ region centre large) : On (lift x) := by
  have hs := (rows checked.jacobian hx).1
  change Good (drive 0) x ∧ _ at hs
  exact ReturnChart.upper hs.1.1 _

theorem response :
    ∃ a ∈ region centre small,
      Function.Periodic (run (lift a)) 800 ∧
      ∀ (i : Fin 5) (j : ℕ), Tendsto (fun n : ℕ => run (input i) (800*n+j))
        atTop (𝓝 (run (lift a) j)) := by
  obtain ⟨a,ha,_,he,_,hi⟩ := return_map
  have e := blocks (lift a) 1
  rw [mul_one,Function.iterate_one,he] at e
  refine ⟨a,ha.1,fun j => ?_,fun i j => ?_⟩
  · have h := advance_blocks (lift a) 1 j
    rw [mul_one,e,add_comm] at h
    exact h
  · have hc := admissible (on_chart (ReturnData.subset ha.1)) j
    exact (hc.tendsto.comp (hi i).2).congr'
      (Eventually.of_forall fun n => (advance_blocks _ n j).symm)

end
end TriOctagon.Tube
