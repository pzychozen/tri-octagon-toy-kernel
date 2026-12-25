module

public import TriOctagon.ABCIdentityLimit
public import TriOctagon.ABCTailBounds

/-! Componentwise continuity of divided arithmetic at zero parameter.
In particular, the denominator guards refer to unperturbed values and
the entire cosine and sinc tails include their removable values. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD Filter Topology
open Eval (Pair)

structure C (f : ℝ → DD ℝ) : Prop where
  c : ContinuousAt (fun b => (f b).c) 0
  d : ContinuousAt (fun b => (f b).d) 0

def CV (f : ℝ → Pair ℝ) := ∀ i, C (fun b => f b i)

variable {f g : ℝ → DD ℝ} {T : ℝ → ℝ}

theorem C.const (a : DD ℝ) : C (fun _ => a) := ⟨continuousAt_const,continuousAt_const⟩

theorem C.plus (hf : C f) (hg : C g) : C (fun b => DD.plus (f b) (g b)) :=
  ⟨hf.c.add hg.c,hf.d.add hg.d⟩

theorem C.sub (hf : C f) (hg : C g) : C (fun b => DD.sub (f b) (g b)) :=
  ⟨hf.c.sub hg.c,hf.d.sub hg.d⟩

theorem C.scale (hf : C f) (a : ℝ) : C (fun b => DD.scale a (f b)) :=
  ⟨continuousAt_const.mul hf.c,continuousAt_const.mul hf.d⟩

theorem C.mul (hf : C f) (hg : C g) (ht : ContinuousAt T 0) :
    C (fun b => DD.mul (T b) (f b) (g b)) :=
  ⟨hf.c.mul hg.c,((hf.d.mul hg.c).add (hf.c.mul hg.d)).add ((ht.mul hf.d).mul hg.d)⟩

theorem C.cube (hf : C f) (ht : ContinuousAt T 0) :
    C (fun b => Eval.cube (T b) (f b)) := (hf.mul hf ht).mul hf ht

theorem C.full (hf : C f) (ht : ContinuousAt T 0) :
    ContinuousAt (fun b => DD.full (T b) (f b)) 0 :=
  hf.c.add (ht.mul hf.d)

theorem C.div (hf : C f) (hg : C g) (ht : ContinuousAt T 0) (h₀ : T 0 = 0)
    (hp : 0 < (g 0).c) : C (fun b => DD.div (T b) (f b) (g b)) := by
  refine ⟨hf.c.div hg.c hp.ne',((hf.d.mul hg.c).sub (hf.c.mul hg.d)).div
    (hg.c.mul (hg.full ht)) ?_⟩
  simp [DD.full,h₀,hp.ne']

theorem C.root (hf : C f) (ht : ContinuousAt T 0) (h₀ : T 0 = 0) (hp : 0 < (f 0).c) :
    C (fun b => DD.root Real.sqrt (T b) (f b)) := by
  refine ⟨hf.c.sqrt,hf.d.div (hf.c.sqrt.add (hf.full ht).sqrt) ?_⟩
  exact (add_pos (Real.sqrt_pos.mpr hp)
    (Real.sqrt_pos.mpr (by simpa [DD.full,h₀] using hp))).ne'

theorem C.den (hf : C f) (hg : C g) (ht : ContinuousAt T 0) (h₀ : T 0 = 0)
    (hp : 0 < (f 0).c) : C (fun b => Eval.den Real.sqrt (T b) (f b) (g b)) := by
  apply ((hf.mul hf ht).plus ((C.const (Eval.T ℝ)).mul (hg.mul hg ht) ht)).root ht h₀
  simpa only [DD.mul,DD.plus,Eval.T,zero_mul,add_zero] using mul_pos hp hp

theorem C.trig (hf : C f) (ht : ContinuousAt T 0) (h₀ : T 0 = 0) (s : Bool) :
    C (fun b => Eval.trig tail s (T b) (f b)) := by
  have hk := (hf.full ht).mul (hf.full ht)
  have hs := (tail_derivative s (w := T 0 * (DD.full (T 0) (f 0) * DD.full (T 0) (f 0)))
    (by simp [h₀])).continuousAt
  exact ⟨continuousAt_const,hk.mul (hs.comp (f := fun b => T b * (DD.full (T b) (f b) * DD.full (T b) (f b))) (ht.mul hk))⟩

theorem C.live (hf : C f) (ht : ContinuousAt T 0) (h₀ : T 0 = 0) (hp : 0 < (f 0).c) :
    ∀ᶠ b in 𝓝 (0:ℝ), 0 < DD.full (T b) (f b) :=
  (hf.full ht).eventually (Ioi_mem_nhds (by simpa [DD.full,h₀] using hp))

variable {r h ρ k : ℝ → Pair ℝ}

theorem CV.anchor (hr : CV r) (u : U) :
    C (fun b => Eval.anchor u (r b)) :=
  (((hr 0).scale (u 0)).plus ((hr 1).scale (u 1))).plus ((hr 2).scale (u 2))

theorem CV.term (hr : CV r) (hh : CV h) (hρ : CV ρ) (ht : ContinuousAt T 0)
    (h₀ : T 0 = 0) (hp : ∀ i, 0 < (ρ 0 i).c) (i j : Site) :
    C (fun b => Eval.term (T b) (r b) (h b) (ρ b) i j) := by
  have hT := C.const (Eval.T ℝ)
  have ha := ((hr j).mul (hr i) ht).plus ((hT.mul (hh j) ht).mul (hh i) ht)
  have hz := ((hh j).mul (hr i) ht).sub ((hr j).mul (hh i) ht)
  have hn := (((ha.mul ha ht).scale (1+1+1)).mul hz ht).sub (hT.mul (hz.cube ht) ht)
  have hd := ((hρ j).cube ht).mul ((hρ i).cube ht) ht
  apply hn.div hd ht h₀
  exact mul_pos (mul_pos (mul_pos (hp j) (hp j)) (hp j))
    (mul_pos (mul_pos (hp i) (hp i)) (hp i))

theorem CV.outR (hr : CV r) (hh : CV h) (hk : CV k) (ht : ContinuousAt T 0)
    (h₀ : T 0 = 0) : CV (fun b => Eval.outR tail (T b) (r b) (h b) (k b)) := by
  intro i
  exact ((hr i).mul ((hk i).trig ht h₀ false) ht).sub
    (((C.const (Eval.T ℝ)).mul (hh i) ht).mul ((hk i).mul ((hk i).trig ht h₀ true) ht) ht)

theorem CV.outI (hr : CV r) (hh : CV h) (hk : CV k) (ht : ContinuousAt T 0)
    (h₀ : T 0 = 0) : CV (fun b => Eval.outI tail (T b) (r b) (h b) (k b)) := by
  intro i
  exact ((hr i).mul ((hk i).mul ((hk i).trig ht h₀ true) ht) ht).plus
    ((hh i).mul ((hk i).trig ht h₀ false) ht)

theorem pr_cont (p : Params ℝ) (X : U) (B : Pair ℝ) (ht : ContinuousAt T 0) :
    CV (fun b => Eval.pr p (T b) X B) := by
  intro i
  refine ⟨continuousAt_const,?_⟩
  simp only [Eval.pr,DD.full]
  fun_prop

theorem pi_cont (p : Params ℝ) (X : U) (B : Pair ℝ) (ht : ContinuousAt T 0) :
    CV (fun b => Eval.pi p (T b) X B) := by
  intro i
  have hT := C.const (Eval.T ℝ)
  have hz := C.const (B i)
  have hL := (((hT.scale ((1+1)*p.u i)).scale (X i)).mul hz ht)
  have hH := (((hT.mul hT ht).scale (X i*X i)).mul hz ht)
  exact (C.const _).sub (((hL.plus hH).plus (hT.mul (hz.cube ht) ht)).scale p.ep)

theorem CV.result (hr : CV r) (hh : CV h) (p : Params ℝ) (X : U) (y : ℝ) :
    ContinuousAt (fun b => Eval.result p X y (r b) (h b)) 0 := by
  have he (k : Bool) :
      ContinuousAt (fun b => Eval.dot (p.V k) (fun j => (h b j).d) + y*p.perp k) 0 :=
    (((continuousAt_const.mul (hh 0).d).add (continuousAt_const.mul (hh 1).d)).add
      (continuousAt_const.mul (hh 2).d)).add continuousAt_const
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (hr 0).d.sub continuousAt_const
  · exact (hr 1).d.sub continuousAt_const
  · exact (hr 2).d.sub continuousAt_const
  · exact he false
  · exact he true

end TriOctagon.ABC.Identity
