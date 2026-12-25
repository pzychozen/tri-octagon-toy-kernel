module

public import TriOctagon.ABCIdentity
public import TriOctagon.ABCStart

/-! The parameter chart approaches the signed-amplitude chart from the
positive side for every fixed normalized coordinate with positive ν. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic Filter Topology
open Strip (V)
variable {u : U} {μ : ℝ} {x : V}

theorem square_coordinate (u : U) (hm : 0 < μ) (hn : 0 < ν x) :
    extended u (Real.sqrt (t μ x)) x = residual u μ x := by
  have ht : 0 < t μ x := div_pos hm hn
  have ha := Real.sq_sqrt ht.le
  have hb : t μ x * ν x = μ := div_mul_cancel₀ _ hn.ne'
  have hc : arcAt u (Real.sqrt (t μ x)) x = chart u μ x := by
    rw [arcAt,ha]
    rfl
  funext i
  simp only [extended,ite_eq_right (Real.sqrt_pos.mpr ht).ne',numeratorAt,ha,hb,hc,
    residual,ite_eq_right hm.ne',ordinary,power]
  split <;> simp only [ha]

theorem right_limit (hu : Host u) (fx : FlipJet.Mu u u = u) (hn : 0 < ν x) :
    Tendsto (fun μ => residual u μ x) (𝓝[>] 0) (𝓝 (limiting u x)) := by
  have ht : Tendsto (fun μ => t μ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_div,t] using
      (show Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const (ν x)
  have ha : Tendsto (fun μ => Real.sqrt (t μ x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht.sqrt
  have hs := (extended_smooth hu fx x).continuousAt.tendsto.comp
    (ha.prodMk_nhds (tendsto_const_nhds (x:=x)))
  rw [← extended_zero]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb using square_coordinate u hb hn

theorem at_zero (hu : Host u) (fx : FlipJet.Mu u u = u) (hn : 0 < ν x)
    (hSafe : ∀ᶠ b in 𝓝[>] (0:ℝ), Safe Real.sqrt tail (params u) b (unscale x))
    (hc : ContinuousWithinAt (fun b => Eval.formula Real.sqrt tail (params u) b (unscale x))
      (Set.Ioi 0) 0) :
    Eval.formula Real.sqrt tail (params u) 0 (unscale x) = residual u 0 x := by
  rw [residual,ite_eq_left rfl]
  apply tendsto_nhds_unique hc
  apply (right_limit hu fx hn).congr'
  filter_upwards [self_mem_nhdsWithin,hSafe] with b hb hs
  have hp : 0 < b := hb
  rw [residual,ite_eq_right hp.ne',exact_formula hu fx hp hn hs]

end TriOctagon.ABC.Identity
