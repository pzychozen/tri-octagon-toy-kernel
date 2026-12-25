module

public import TriOctagon.ABCFull
public import TriOctagon.ABCFormula

/-! The actual complex prestage, harmonic pair and gauge in signed-amplitude
coordinates. No Taylor truncation is used in these identities. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic Alternating M2Series
open Strip (V)
open scoped ComplexConjugate

def pack (a : ℝ) (r s : U) : Tri := fun i => ⟨r i,a * s i⟩

variable {u : U} {a τ : ℝ}
theorem presented (u : U) (μ : ℝ) (x : V) :
    BranchChart.slice u (chart u μ x) = pack (Real.sqrt (t μ x))
      (fun i => u i + t μ x * realPart x i)
      (fun i => mode u i + t μ x * companion u (unscale x 3) i) := by
  funext i
  apply Complex.ext
  · simp only [BranchChart.slice,realPart,StripGraph.coord,pack]
    split_ifs <;> rfl
  · change BranchChart.basis u false i *
        (Real.sqrt (t μ x)*(val u FlipJet.q₁-t μ x*unscale x 3*val u FlipJet.q₂)) +
        BranchChart.basis u true i *
        (Real.sqrt (t μ x)*(val u FlipJet.q₂+t μ x*unscale x 3*val u FlipJet.q₁)) =
        Real.sqrt (t μ x)*(mode u i + t μ x * companion u (unscale x 3) i)
    rw [mode_repr,companion]
    ring

def realStage (u X Y : U) (τ : ℝ) : U := fun i =>
  u i + τ * (FlipJet.radialMap u X i - 1/20 *
     (3*u i*τ*X i^2 + u i *Y i^2 + τ^2*X i^3 + τ*X i*Y i^2))

def imagStage (u X Y : U) (τ : ℝ) : U := fun i =>
  FlipJet.Mu u Y i - 1/20 * (2*u i*τ*X i*Y i + τ^2*X i^2*Y i + τ*Y i^3)

theorem prestage (fx : FlipJet.Mu u u = u) (ha : a^2 = τ) (X Y : U) :
    Native.pre (1/20) (1/5) (M2Series.model u).k (pack a (fun i => u i + τ*X i) Y) =
      pack a (realStage u X Y τ) (imagStage u X Y τ) := by
  subst τ
  funext i
  have h := congrFun fx i
  apply Complex.ext
  all_goals
    simp only [Native.pre,Graph.lap_total,Graph.total,pack,← Complex.ofReal_pow,
      Complex.sq_norm,Complex.normSq_apply,realStage,imagStage]
    norm_num [pow_two]
    simp only [FlipJet.Mu,FlipJet.radialMap,FlipJet.d,FlipJet.diag,val_mul,val_add,val_sub,
      FlipJet.sumR,FlipJet.sq,FlipJet.u,val_coord,coefficient_eps,coefficient_well,
      FlipJet.g_val,coefficient_three,val_one] at h ⊢
  · linear_combination h
  · ring

theorem radius (ha : a^2 = τ) (r s : U) (i : Site) :
    ‖pack a r s i‖ = Real.sqrt (r i ^ 2 + τ * s i ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← ha]
  simp only [pack, pow_two]
  congr 1
  ring

def wedge (τ : ℝ) (r s : U) (i j : Site) :=
  let d := s j * r i - r j * s i
  let c := r j * r i + τ * s j * s i
  (3*c^2*d - τ*d^3) /
    (Real.sqrt (r j^2+τ*s j^2)^3 * Real.sqrt (r i^2+τ*s i^2)^3)

theorem pair_exact (ha : a^2 = τ) (r s : U) (i j : Site)
    (hi : pack a r s i ≠ 0) (hj : pack a r s j ≠ 0) :
    Native.pair (pack a r s i) (pack a r s j) = a * wedge τ r s i j := by
  let x := pack a r s i
  let y := pack a r s j
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hj
  have hs : Real.sin (y.arg - x.arg) = a*(s j * r i - r j * s i) / (‖y‖ * ‖x‖) := by
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hi,Complex.cos_arg hj]
    change a * s j / ‖y‖ * (r i / ‖x‖) - r j / ‖y‖ * (a * s i / ‖x‖) = _
    field_simp
  have hc : Real.cos (y.arg - x.arg) = (r j * r i + τ * s j * s i) / (‖y‖ * ‖x‖) := by
    rw [Real.cos_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hi,Complex.cos_arg hj]
    change r j / ‖y‖ * (r i / ‖x‖) + a * s j / ‖y‖ * (a * s i / ‖x‖) = _
    rw [← ha]
    field_simp
  have e (b : ℝ) : Real.sin (3*b) = 3*(Real.cos b)^2*Real.sin b-(Real.sin b)^3 := by
    rw [Real.sin_three_mul]
    linear_combination -3*Real.sin b * (Real.sin_sq_add_cos_sq b)
  change Real.sin (3*(y.arg-x.arg)) = _
  rw [e,hs,hc,wedge,← radius ha r s i,← radius ha r s j]
  change _ = a * ((3*(r j * r i + τ * s j * s i)^2 * (s j * r i - r j * s i) -
    τ*(s j * r i - r j * s i)^3) / (‖y‖^3 * ‖x‖^3))
  rw [← ha]
  field_simp

def Safe (sqrt : ℝ → ℝ) (tail : Bool → ℝ → ℝ) (p : Params ℝ) (μ : ℝ) (x : I → ℝ) : Prop :=
  let t := μ/x 4
  let X := fun i => x (StripGraph.coord i)
  let B := Eval.b p (x 3)
  let r := Eval.pr p t X B
  let h := Eval.pi p t X B
  let ρ := Eval.radii sqrt t r h
  let k := Eval.phase p t (x 4) r h ρ
  let a := Eval.outR tail t r h k
  let z := Eval.outI tail t r h k
  let hr := Eval.anchor p.u a
  let hi := Eval.anchor p.u z
  let d := Eval.den sqrt t hr hi
  (∀ i, 0 < DD.full t (ρ i)) ∧ 0 < DD.full t d

theorem anchor_pack (p : Model) (a : ℝ) (r s : U) :
    Alternating.anchor p (pack a r s) = ⟨BranchChart.dot p.u r, a * BranchChart.dot p.u s⟩ := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  rw [Alternating.anchor,he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  apply Complex.ext <;> simp [pack,BranchChart.dot] <;> ring

theorem anchor_norm (ha : a^2 = τ) (p : Model) (r s : U) :
    ‖Alternating.anchor p (pack a r s)‖ =
      Real.sqrt ((BranchChart.dot p.u r)^2+τ*(BranchChart.dot p.u s)^2) := by
  rw [anchor_pack,Complex.norm_def,Complex.normSq_apply,← ha]
  congr 1
  simp only [pow_two]
  ring

theorem gauge_pack (ha : a^2 = τ) (p : Model) (r s : U) :
    gauge p (pack a r s) =
      let hr := BranchChart.dot p.u r
      let hi := BranchChart.dot p.u s
      let d := ‖Alternating.anchor p (pack a r s)‖
      pack a (fun i => (r i*hr+τ*s i*hi)/d) (fun i => (s i*hr-r i*hi)/d) := by
  funext i
  change conj (Alternating.anchor p (pack a r s) / (‖Alternating.anchor p (pack a r s)‖:ℂ)) * pack a r s i = _
  rw [anchor_pack,← ha]
  apply Complex.ext <;> simp [pack,div_eq_mul_inv,← Complex.ofReal_inv] <;> ring

theorem critical_projection (hu : Host u) (fx : FlipJet.Mu u u = u)
    (b : Bool) (z : ℝ) :
    BranchChart.dot (BranchChart.basis u b)
      (fun i => FlipJet.Mu u (mode u) i + u i * (val u FlipJet.critical *
        (3 * (FlipJet.Mu u (mode u) (i+1) / u (i+1) - FlipJet.Mu u (mode u) i / u i) +
         3 * (FlipJet.Mu u (mode u) (i+2) / u (i+2) - FlipJet.Mu u (mode u) i / u i))) -
        u i*z) = -main u b := by
  let f := fun j => FlipJet.Mu u (mode u) j / u j
  let g := 3 * val u FlipJet.critical * FlipJet.sumR f - z
  have hp (i : Site) :
      FlipJet.Mu u (mode u) i + u i * (val u FlipJet.critical *
        (3 * (f (i+1) - f i) + 3 * (f (i+2) - f i))) - u i*z =
      (1-9*val u FlipJet.critical) * val u FlipJet.m₁ * mode u i + g*u i := by
    have he : f i * u i = FlipJet.Mu u (mode u) i := div_mul_cancel₀ _ (FlipJet.pos hu i).ne'
    have h2 : i + 2 = i - 1 := by exact (by decide : ∀ j : Site, j+2=j-1) i
    rw [h2]
    unfold g
    linear_combination 3 * val u FlipJet.critical * u i * neighbors f i +
      (1-9*val u FlipJet.critical) * right_mode hu fx i - 9 * val u FlipJet.critical * he
  have he : BranchChart.dot u (BranchChart.basis u b) = 0 := by
    obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal (FlipJet.pos hu 0)
    cases b; exact h₁; exact h₂
  have hc : (1-9*val u FlipJet.critical)*val u FlipJet.m₁ = -1 := by simpa using (FlipJet.crossing hu 0).1
  rw [← mode_dot hu b]
  unfold BranchChart.dot at he ⊢
  dsimp only [f] at hp
  simp only [hp,hc]
  linear_combination g*he

end TriOctagon.ABC.Identity
