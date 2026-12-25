module

public import TriOctagon.PhaseBlend
public import TriOctagon.TurnOpen

/-! Differentiation with respect to a single shared phase strength.
Variation of the prestage is propagated through the graph and onsite
terms. In the kick, the variation in its input is multiplied by zero
at the expansion point. Continuity of the unscaled force suffices. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology

def sq (p : ℂ) := p.re*p.re+p.im*p.im
def dsq (p y : ℂ) := y.re*p.re+p.re*y.re + (y.im*p.im+p.im*y.im)
def push (g ε : ℝ) (p y : Tri) : Tri := fun i =>
  y i + ((ε:ℂ)*y i*(1-(sq (p i):ℂ)) + (ε:ℂ)*p i*(0-(dsq (p i) (y i):ℂ))) +
  (g:ℂ)*(y (i-1)+y (i+1)-2*y i)

theorem pre_eq (g ε : ℝ) (p : Tri) (i : Site) :
    Native.pre ε g 1 p i = p i + (ε:ℂ)*p i*(1-(sq (p i):ℂ)) +
      (g:ℂ)*(p (i-1)+p (i+1)-2*p i) := by
  simp only [Native.pre,Native.lap,Pi.one_apply,← Complex.ofReal_pow,Complex.sq_norm,
    Complex.normSq_apply,sq,Complex.ofReal_one]

set_option maxHeartbeats 1500000 in
theorem interpolate_pre (g ε : ℝ) (p y : Tri) :
    interpolate blend (fun l => Native.pre ε g 1 (blend 1 l p y)) = push g ε p y := by
  funext i
  simp only [interpolate,blend,pre_eq,push,sq,dsq,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,one_mul]
  push_cast
  ring

theorem Shape.push {f v : ℝ → Tri} {j p : J} {c d : Common} {φ : ℝ}
    (hf : Shape f j c φ) (hv : ShapeChange v p d φ) (g ε : ℝ) :
    ∃ e, ShapeChange (fun t => PhaseResponse.push g ε (f t) (v t))
      (amplitudeChange (1-3*g) ε j p) e φ := by
  have h := interpolate_shape (fun l => (hf.perturb hv l).pre g ε)
  simp only [interpolate_pre,interpolate_amp] at h
  exact ⟨_,h⟩

def Path (f : ℝ → Tri) (v : Tri) := ∀ i : Site, HasDerivAt (fun r => f r i) (v i) 0

variable {f : ℝ → Tri} {v : Tri}

theorem Path.pre (hf : Path f v) (g ε : ℝ) :
    Path (fun r => Native.pre ε g 1 (f r)) (push g ε (f 0) v) := by
  intro i
  have hr : HasDerivAt (fun r => (f r i).re) (v i).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hf i)
  have hi : HasDerivAt (fun r => (f r i).im) (v i).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hf i)
  have hs : HasDerivAt (fun r => (sq (f r i):ℂ)) (dsq (f 0 i) (v i):ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hr.mul hr).add (hi.mul hi))
  have hh := (hf i).add (((hf i).const_mul (ε:ℂ)).mul ((hasDerivAt_const (0:ℝ) (1:ℂ)).sub hs))
  have hl := (((hf (i-1)).add (hf (i+1))).sub ((hf i).const_mul 2)).const_mul (g:ℂ)
  simp only [pre_eq]
  exact hh.add hl

theorem zero_product {k : ℝ → ℝ} (hk : ContinuousAt k 0) :
    HasDerivAt (fun r => r*k r) (k 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hk.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp [smul_eq_mul,ht]

theorem Path.sync (hf : Path f v) (h : ∀ i, f 0 i ≠ 0) :
    Path (fun r => Native.sync r (f r)) (v + tangent (f 0)) := by
  intro i
  have hp (j : Site) := TurnOpen.continuous_pair (hf i).continuousAt (hf j).continuousAt (h i) (h j)
  have hk : HasDerivAt (fun r => Native.kick r (f r) i) (force (f 0) i) 0 := by
    simpa only [Native.kick,force,one_mul,Pi.add_apply] using
      zero_product ((hp (i-1)).add (hp (i+1)))
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hk).mul_const Complex.I).cexp
  have hm := (hf i).mul hd
  simp [tangent,Native.sync,Native.turn,Native.kick,force] at hm ⊢
  exact hm

end TriOctagon.PhaseResponse
