module

public import TriOctagon.ABCInverse
public import TriOctagon.CaptureTrap
public import TriOctagon.StripPath

/-! An independent endpoint argument. Invert the chart on the native
terminal estimate. The whole resulting box falls in the last patch,
so its sole root must be the repaired M3 point. No forward endpoint
residual or assumed M3 uniqueness is required. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Boxes ZInterval
open Strip (V reflect)
open BranchChart (q)

def endBox (i : I) : Box :=
  ⟨StripEndpoint.endInt i * 10^18 - 3*10^24,StripEndpoint.endInt i * 10^18 + 3*10^24⟩
def e1 := (eval FlipJet.q₁).v
def e2 := (eval FlipJet.q₂).v
def amp := plus (times e1 (endBox 3)) (times e2 (endBox 4))
def normalBoxes : I → Box :=
  let b := invert (sq amp)
  let y := minus (times e1 (endBox 4)) (times e2 (endBox 3))
  ![times (endBox 0) b,times (endBox 1) b,times (endBox 2) b,
    times y (invert (cube amp)),times ⟨5*10^27,5*10^27⟩ b]

def Fits (c : ℤ) (i : I) (box : Box) :=
  (c-denom) * (weight i * 10^26) ≤ box.lo * denom ∧
  box.hi * denom ≤ (c+denom) * (weight i * 10^26)

instance (c : ℤ) (i : I) (box : Box) : Decidable (Fits c i box) := by unfold Fits; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem fits_last : ∀ i : I, Fits ((record 127).c i) i (normalBoxes i) := by decide +kernel

theorem contains {i : I} {c : ℤ} {b : Box} {x : ℝ} (hc : Fits c i b) (hx : In b x) :
    |x / units i - c/denom| ≤ 1 := by
  have hd : (0:ℝ) < denom := by norm_num [denom]
  have hw := units_pos i
  have hlo : ((c:ℝ)-denom) * (weight i * (10:ℝ)^26) ≤ b.lo * (denom:ℝ) := by exact_mod_cast hc.1
  have hhi : b.hi * (denom:ℝ) ≤ ((c:ℝ)+denom) * (weight i * (10:ℝ)^26) := by exact_mod_cast hc.2
  have hl := mul_le_mul_of_nonneg_right hx.1 hd.le
  have hh := mul_le_mul_of_nonneg_right hx.2 hd.le
  unfold Boxes.S at hl hh
  rw [abs_le]
  constructor <;> field_simp <;> unfold units <;> norm_num at * <;> linarith only [hl,hh,hlo,hhi]

variable {u : U} {z : V}

theorem fits_domain {b : I → Box} {p : Record} {μ : ℝ}
    (hf : ∀ i, Fits (p.c i) i (b i)) (hz : ∀ i, In (b i) (normalized u μ z i)) :
    inverse u μ z ∈ domain p := by
  change dist (inverse u μ z) (center p) ≤ 1
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  exact contains (hf i) (hz i)

theorem invert_estimate (hu : Host u) (hz : dist z StripEndpoint.target ≤ 3/10^6) :
    0 < projection u z ∧ inverse u (1/200) z ∈ domain (record 127) := by
  have hv (i : I) : In (endBox i) (z i) := by
    rw [dist_eq_norm] at hz
    have hx := (norm_le_pi_norm _ i).trans hz
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_le,StripEndpoint.target] at hx
    norm_num [In,endBox,S]
    constructor <;> linarith only [hx.1,hx.2]
  have h₁ : In e1 (val u FlipJet.q₁) := sound hu _ (by decide +kernel)
  have h₂ : In e2 (val u FlipJet.q₂) := sound hu _ (by decide +kernel)
  have ha : In amp (projection u z) := (h₁.mul (hv 3)).add (h₂.mul (hv 4))
  have hb := reciprocal ha.pow2 (by decide +kernel)
  have hc := reciprocal ha.pow3 (by decide +kernel)
  refine ⟨StripJet.positive_of ha (by decide +kernel),fits_domain fits_last ?_⟩
  intro i
  unfold normalized
  simp only [div_eq_mul_inv]
  fin_cases i
  · exact (hv 0).mul hb
  · exact (hv 1).mul hb
  · exact (hv 2).mul hb
  · exact ((h₁.mul (hv 4)).sub (h₂.mul (hv 3))).mul hc
  · exact In.mul (by norm_num [In,S]) hb

theorem terminal_root (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∃ z ∈ StripNewton.domain, q (model u (1/200)) z = reflect z ∧
      StripEndpoint.Up z ∧ 0 < projection u z ∧ inverse u (1/200) z ∈ domain (record 127) := by
  have h := CriticalSeed.seed hu fx
  have hp := h.params (μ:=1/200) (by norm_num [StripCase.window])
  obtain ⟨z,⟨hz,he⟩,_⟩ := hp.existsUnique
  have hl := hp.lip hz StripEndpoint.member
  rw [(hp.fixed_iff _).mpr he] at hl
  have hd : dist z StripEndpoint.target ≤ 3/10^6 := by
    linarith only [hl,StripEndpoint.error h,dist_triangle z
      (StripNewton.update (Alternating.paper u (val u FlipJet.m₁) (1/200)) StripEndpoint.target) StripEndpoint.target]
  exact ⟨z,hz,he,StripEndpoint.strict hd,invert_estimate hu hd⟩

variable {f : ℝ → V} {μ : ℝ}

theorem join_terminal (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    branch u f (1/200) ∈ StripNewton.domain ∧ StripEndpoint.Up (branch u f (1/200)) := by
  obtain ⟨z,hz,he,hp,ha,hb⟩ := terminal_root hu fx
  have hm : (0:ℝ) < 1/200 := by norm_num
  have ht : (1/200:ℝ) ∈ BranchPatches.interval 127 := by
    norm_num [BranchPatches.interval,BranchPatches.node]
  have hn : 0 < ν (inverse u (1/200) z) := by rw [inverse_nu]; positivity
  have hw := chart_inverse hu hm ha
  have hr : residual u (1/200) (inverse u (1/200) z) = 0 := by
    rw [equivalent hm hn,hw]
    exact he
  obtain ⟨hx,hy⟩ := hf.2 127 (by decide) _ ht
  have hg := unique (pass ⟨127,by decide⟩) (hi _ (by decide : 127<128)) ht hx hb hy hr
  rw [branch,hg,hw]
  exact ⟨hz,hp⟩

theorem repaired (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    StripEndpoint.Up (branch u f (1/200)) ∧
    (∀ z, CaptureSlope.Closed z → q (model u (1/200)) (q (model u (1/200)) z) = z →
      z = branch u f (1/200)) := by
  have hp := (join_terminal hu fx hi hf).2
  have he := (ABC.oriented hu hf (μ:=1/200) (by norm_num [positive])).1
  obtain ⟨_,_,p,_,_,_,_,hp'⟩ := CaptureTrap.trap (CriticalSeed.seed hu fx)
  have hz : branch u f (1/200) = p := by
    apply hp' _ (CaptureSlope.Closed.of_up hp)
    change q (model u (1/200)) (q (model u (1/200)) _) = _
    rw [he,BranchChart.equivariant,he,Strip.involution]
  exact ⟨hp,fun z h₁ h₂ => (hp' z h₁ h₂).trans hz.symm⟩

theorem terminal_strip (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : Inputs (residual u)) (hf : Graph (residual u) f) (ht : μ ∈ StripPath.I) :
    branch u f μ ∈ StripNewton.domain ∧
    ∀ z ∈ StripNewton.domain, q (model u μ) z = reflect z → z = branch u f μ := by
  have hs := CriticalSeed.seed hu fx
  have hh (b : ℝ) (hb : b ∈ StripPath.I) : b ∈ positive :=
    ⟨lt_of_lt_of_le (by norm_num) hb.1,hb.2⟩
  have hr (b : ℝ) (hb : b ∈ StripPath.I) := (ABC.oriented hu hf (hh b hb)).1
  have hc := (continuous hf u).mono (show StripPath.I ⊆ corridor from fun b hb => included (hh b hb))
  have hz := StripPath.no_exit hs hc hr (join_terminal hu fx hi hf).1 ht
  exact ⟨hz,fun _ hx he => (hs.params ht).unique hx hz he (hr μ ht)⟩

end TriOctagon.ABC
