module

public import TriOctagon.D1Regular
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The complete seven-variable D1 derivative in normalized coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped ComplexConjugate

def da (v : Tri) (i : Site) : ℂ := v i / 2 - (v i).re +
  (ζ*v (i+1) + conj ζ*v (i-1) - 2*v i)/6
def dp (h : ℝ) (v : Tri) (i : Site) : ℂ := v i + h*da v i
def dd (v : Tri) (i : Site) : ℝ :=
  ((v (i-1)).im + (v (i+1)).im - 2*(v i).im)/10
def border (h : ℝ) (y : Unknown) : Unknown :=
  (fun i => da y.1 i + ((dd (dp h y.1) i-y.2:ℝ):ℂ)*Complex.I,
    (∑ i, (y.1 i).im)/3)

theorem dre {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).re) v.re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hf
theorem dim {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).im) v.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hf

theorem dtriple {f g : ℝ → ℂ} {v z : ℂ} (hf : HasDerivAt f v 0)
    (hg : HasDerivAt g z 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    HasDerivAt (fun t => triple (f t) (g t)) (3*(z.im-v.im)) 0 := by
  have ha := ((dre hf).mul (dim hg)).sub ((dre hg).mul (dim hf))
  have hb := ((hf.differentiableAt.norm ℂ (by simp [hf₀])).mul
    (hg.differentiableAt.norm ℂ (by simp [hg₀]))).hasDerivAt
  have hs : HasDerivAt (fun t => sine (f t) (g t)) (z.im-v.im) 0 := by
    convert! ha.div hb (by simp [hf₀,hg₀]) using 1
    simp [hf₀,hg₀]
  convert! (hs.const_mul 3).sub ((hs.pow 3).const_mul 4) using 1
  simp [hf₀,hg₀,sine]

theorem dE {f : ℝ → ℝ} {a : ℝ} (h : ℝ) (hf : HasDerivAt f a 0) (h₀ : f 0 = 0) :
    HasDerivAt (fun t => E h (f t)) (a*Complex.I) 0 := by
  have hs := ((remExp_diff.contDiffAt (x := h*f 0)).analyticAt.dslope 0).differentiableAt
  have hu := (hs.comp 0 (hf.const_mul h).differentiableAt).hasDerivAt
  convert! hf.ofReal_comp.mul hu using 1
  simp [h₀,dslope_same,remExp_deriv.deriv]

theorem dw (y : Unknown) (i : Site) :
    HasDerivAt (fun t : ℝ => w (t • y) i) (y.1 i) 0 := by
  simpa [w] using (((hasDerivAt_id' (0:ℝ)).smul_const (y.1 i)).const_add 1)

theorem damp (y : Unknown) (i : Site) :
    HasDerivAt (fun t : ℝ => amp 0 (w (t • y)) i) (da y.1 i) 0 := by
  have hu := dw y i
  have hr := dre hu
  have hi := dim hu
  have hn : HasDerivAt (fun t : ℝ => Complex.normSq (w (t • y) i))
      (2*(y.1 i).re) 0 := by
    simp only [Complex.normSq_apply]
    convert! (hr.mul hr).add (hi.mul hi) using 1
    simp [two_mul]
  have hv := ((hn.div_const 2).const_sub 1).ofReal_comp
  have hb := (((dw y (i+1)).const_mul ζ).add ((dw y (i-1)).const_mul (conj ζ))).sub
    (hu.const_mul 2)
  simp only [amp,Pi.zero_apply,add_zero]
  convert! (hu.mul hv).add (hb.div_const 6) using 1
  simp [da]
  ring

theorem dstage (h : ℝ) (y : Unknown) (i : Site) :
    HasDerivAt (fun t : ℝ => stage h 0 (w (t • y)) i) (dp h y.1 i) 0 :=
  (dw y i).add ((damp y i).const_mul (h:ℂ))

theorem ddose (h : ℝ) (y : Unknown) (i : Site) :
    HasDerivAt (fun t : ℝ => dose (stage h 0 (w (t • y))) i) (dd (dp h y.1) i) 0 := by
  have hd (j : Site) := dtriple (dstage h y i) (dstage h y j) (by simp) (by simp)
  convert! ((hd (i-1)).add (hd (i+1))).div_const 30 using 1
  unfold dd; ring

theorem directional (h : ℝ) (y : Unknown) :
    HasDerivAt (fun t : ℝ => residual (h,0) (t • y)) (border h y) 0 := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_) ?_
  · intro i
    have hm := (hasDerivAt_id' (0:ℝ)).smul_const y.2
    have he := dE h ((ddose h y i).sub hm) (by simp)
    convert! (damp y i).add ((dw y i).mul he) using 1
    simp
  · have hs (i : Site) : HasDerivAt (fun t : ℝ => ((t • y).1 i).im) (y.1 i).im 0 := by
      simpa using dim ((hasDerivAt_id' (0:ℝ)).smul_const (y.1 i))
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hs i)).div_const 3

end TriOctagon.D1
