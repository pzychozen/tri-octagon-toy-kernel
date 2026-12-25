module

public import TriOctagon.PhaseModes

/-! The exact prestage preserves the full expansion, including the
orders of its remainder terms. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real

theorem EvenJ.scale {f : ℝ → ℝ} {a b c : ℝ} (h : EvenJ f a b c) (k : ℝ) :
    EvenJ (fun t => k*f t) (k*a) (k*b) (k*c) := by
  simpa using (EvenJ.const k).mul h

variable {f : ℝ → Tri} {j : J} {c : Common} {φ : ℝ}

theorem Shape.total_re (h : Shape f j c φ) :
    EvenJ (fun t => (Graph.total (f t)).re) 3 (3*c.M) (3*c.U₀) := by
  have hz := (((h 0).real.add (h 1).real).add (h 2).real)
  obtain ⟨hq,hs,_⟩ := plane φ
  unfold sum at hq hs
  simp only [Graph.total,Complex.add_re]
  convert hz using 1
  · norm_num
  · simp only [x]
    linear_combination -j.X*hs
  · simp only [u]
    linear_combination -c.Us*hs-j.E*sin (3*φ)*hq

theorem Shape.total_im (h : Shape f j c φ) :
    OddJ (fun t => (Graph.total (f t)).im) 0 (3*j.D*sin (3*φ)) (3*c.Q*sin (3*φ)) := by
  have hz := (((h 0).imag.add (h 1).imag).add (h 2).imag)
  obtain ⟨hq,hs,_⟩ := plane φ
  unfold sum at hq hs
  simp only [Graph.total,Complex.add_im]
  convert hz using 1
  · simp only [y]
    linear_combination -j.A*hq
  · simp only [v]
    linear_combination -c.B*hq
  · simp only [w]
    linear_combination -c.P*hq-j.R*sin (3*φ)*hs

theorem pre_split (g ε : ℝ) (z : Tri) (i : Site) :
    (Native.pre ε g 1 z i).re =
      (1-3*g)*(z i).re + g*(Graph.total z).re - ε*((z i).re*(‖z i‖^2-1)) ∧
    (Native.pre ε g 1 z i).im =
      (1-3*g)*(z i).im + g*(Graph.total z).im - ε*((z i).im*(‖z i‖^2-1)) := by
  simp only [Native.pre,Graph.lap_total,Pi.one_apply,← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
  norm_num
  constructor <;> ring

theorem Shape.pre (h : Shape f j c φ) (g ε : ℝ) :
    Shape (fun t => Native.pre ε g 1 (f t)) (amplitude (1-3*g) ε j)
      (commonAmp (1-3*g) ε j c) φ := by
  intro i
  have hq := (h i).square.sub (EvenJ.const 1)
  have hr := (((h i).real.scale (1-3*g)).add (h.total_re.scale g)).sub
    (((h i).real.mul hq).scale ε)
  have hi := (((h i).imag.scale (1-3*g)).add (h.total_im.scale g)).sub
    (((h i).imag.mul hq).scale ε)
  constructor
  · simp only [(pre_split _ _ _ _).1,← ampX,← ampU]
    convert hr using 1 <;> ring
  · simp only [(pre_split _ _ _ _).2,← ampV,← ampW]
    convert hi using 1
    · simp only [y,amplitude]; ring
    all_goals ring

end TriOctagon.PhaseResponse
