module

public import TriOctagon.ABCIdentityPath

/-! At zero, positivity of the host suffices for the internal guards.
Continuity identifies the resulting value with the full affine onset
equation, without any interval or graph assumption. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD Filter Topology
open Strip (V)

theorem onset_formula {u : U} {x : V} (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hn : 0 < ν x) :
    Eval.formula Real.sqrt tail (params u) 0 (unscale x) = residual u 0 x := by
  let T := fun b => t b x
  let X := realPart x
  let p := params u
  let B := Eval.b p (unscale x 3)
  let r := fun b => Eval.pr p (T b) X B
  let h := fun b => Eval.pi p (T b) X B
  let ρ := fun b => Eval.radii Real.sqrt (T b) (r b) (h b)
  let k := fun b => Eval.phase p (T b) (ν x) (r b) (h b) (ρ b)
  let y := fun b => Eval.outR tail (T b) (r b) (h b) (k b)
  let z := fun b => Eval.outI tail (T b) (r b) (h b) (k b)
  let ar := fun b => Eval.anchor u (y b)
  let ai := fun b => Eval.anchor u (z b)
  let d := fun b => Eval.den Real.sqrt (T b) (ar b) (ai b)
  let R := fun b => Eval.qr (T b) (y b) (z b) (ar b) (ai b) (d b)
  let H := fun b => Eval.qi (T b) (y b) (z b) (ar b) (ai b) (d b)
  have ht : ContinuousAt T 0 := continuousAt_id.div_const _
  have h₀ : T 0 = 0 := zero_div _
  have hr : CV r := pr_cont p X B ht
  have hh : CV h := pi_cont p X B ht
  have hrp (i : Site) : 0 < (r 0 i).c := FlipJet.pos hu i
  have hρ : CV ρ := fun i => (hr i).den (hh i) ht h₀ (hrp i)
  have hρp (i : Site) : 0 < (ρ 0 i).c :=
    (hrp i).trans_eq (den_zero (T 0) (h 0 i) (hrp i)).symm
  have hk : CV k := fun i =>
    (C.const ⟨p.lc,ν x⟩).mul ((hr.term hh hρ ht h₀ hρp i (i+1)).plus
      (hr.term hh hρ ht h₀ hρp i (i+2))) ht
  have hy : CV y := hr.outR hh hk ht h₀
  have hz : CV z := hr.outI hh hk ht h₀
  have ey : atZero (y 0) = u := by
    funext i
    simp only [y,atZero,Eval.outR,sub,mul,Eval.T,Eval.trig,mul_one,zero_mul,sub_zero]
    rfl
  have har : C ar := hy.anchor u
  have hai : C ai := hz.anchor u
  have hap : 0 < (ar 0).c := anchor_pos hu ey
  have hd : C d := har.den hai ht h₀ hap
  have hdp : 0 < (d 0).c := hap.trans_eq (den_zero (T 0) (ai 0) hap).symm
  have hR : CV R := fun i => (((hy i).mul har ht).plus
    (((C.const (Eval.T ℝ)).mul (hz i) ht).mul hai ht)).div hd ht h₀ hdp
  have hH : CV H := fun i => (((hz i).mul har ht).sub
    ((hy i).mul hai ht)).div hd ht h₀ hdp
  refine at_zero hu fx hn ?_ (hR.result hH p X (unscale x 3)).continuousWithinAt
  have hpos : ∀ᶠ b in 𝓝 (0:ℝ), ∀ i, 0 < full (T b) (ρ b i) :=
    eventually_all.mpr (fun i => (hρ i).live ht h₀ (hρp i))
  exact (hpos.and (hd.live ht h₀ hdp)).filter_mono nhdsWithin_le_nhds

end TriOctagon.ABC.Identity
