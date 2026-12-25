module

public import TriOctagon.NPC

/-! The real Gram determines a complex Gram up to simultaneous conjugation.
The sign choice uses one nonzero imaginary pivot when it exists. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Coherence Symmetry
open scoped ComplexConjugate

def flip (x : Tri) : Tri := fun i => conj (x i)

theorem flip_raw (x : Tri) (i j : Site) : raw (flip x) i j = conj (raw x i j) := by
  simp [flip,raw]

theorem flip_pre (x : Tri) : stage (flip x) = flip (stage x) := by
  funext i
  simp [stage,pre,lap,flip,map_ofNat]

theorem flip_step (x : Tri) : phaseStep (flip x) = flip (phaseStep x) := by
  change sync _ (stage (flip x)) = flip (sync _ (stage x))
  rw [flip_pre]
  funext i
  have hk : kick (1/300) (flip (stage x)) i = -kick (1/300) (stage x) i := by
    simp only [kick,flip,pair_conj]
    ring
  simp only [sync,turn,hk]
  simp [flip,sync,turn,← Complex.exp_conj]

theorem flip_real (x : Tri) : realGram (flip x) = realGram x := by
  funext i j
  rw [realGram,flip_raw,Complex.conj_re]
  rfl

theorem minor (x : Tri) (i j k l : Site) :
    (raw x i j).im * (raw x k l).im =
    realGram x i k * realGram x j l - realGram x i l * realGram x j k := by
  simp [realGram,raw]
  ring

theorem real_fibres {x y : Tri} (h : realGram x = realGram y) :
    raw x = raw y ∨ raw x = raw (flip y) := by
  have hre (i j : Site) : (raw x i j).re = (raw y i j).re :=
    congrFun (congrFun h i) j
  have he (i j k l : Site) : (raw x i j).im * (raw x k l).im =
      (raw y i j).im * (raw y k l).im := by rw [minor,minor,h]
  have hs (i j : Site) : (raw x i j).im ^ 2 = (raw y i j).im ^ 2 := by
    rw [sq,sq,he]
  by_cases hz : ∀ i j, (raw y i j).im = 0
  · left
    funext i j
    refine Complex.ext (hre i j) ?_
    rw [hz]
    exact sq_eq_zero_iff.mp (by rw [hs,hz,zero_pow (by decide)])
  push Not at hz
  obtain ⟨k,l,hkl⟩ := hz
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hs k l) with hs'|hs'
  · left
    funext i j
    refine Complex.ext (hre i j) (mul_right_cancel₀ hkl ?_)
    simpa only [hs'] using he i j k l
  · right
    funext i j
    rw [flip_raw]
    refine Complex.ext (hre i j) (mul_right_cancel₀ hkl ?_)
    rw [Complex.conj_im,neg_mul,← he,hs',mul_neg,neg_neg]

theorem real_closed {x y : Tri} (h : realGram x = realGram y) (hy : Admitted y) :
    realGram (phaseStep x) = realGram (phaseStep y) := by
  have hd {z : Tri} (he : raw x = raw z) (hv : ∀ i, stage z i ≠ 0) :
      realGram (phaseStep x) = realGram (phaseStep z) := by
    have hm : raw (phaseStep x) = raw (phaseStep z) := Coherence.autonomous he hv (1/300)
    unfold realGram
    rw [hm]
  rcases real_fibres h with hr|hr
  · exact hd hr (stage_nonzero hy)
  · have hv : ∀ i, stage (flip y) i ≠ 0 := by
      rw [flip_pre]
      intro i
      simp [flip,stage_nonzero hy i]
    rw [hd hr hv,flip_step,flip_real]

theorem real_diagonal (x : Tri) (i : Site) : realGram x i i = intensities x i := by
  rw [realGram,diagonal,Complex.ofReal_re]
  rfl

theorem real_symmetric (x : Tri) (i j : Site) : realGram x i j = realGram x j i := by
  simp [realGram,raw]
  ring

theorem real_energy {x y : Tri} (h : realGram x = realGram y) :
    intensities x = intensities y ∧ edge x = edge y ∧ potential x = potential y ∧
    prestageSq x = prestageSq y := by
  have he : intensities x = intensities y := by
    funext i
    rw [← real_diagonal,← real_diagonal,h]
  have hd : edge x = edge y := by rw [← edge_formula,← edge_formula,he,h]
  refine ⟨he,hd,?_,?_⟩
  · rw [potential,potential,he,hd]
  · rw [← trace_formula,← trace_formula,he,h]

end TriOctagon.NPC
