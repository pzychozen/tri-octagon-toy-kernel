module

public import TriOctagon.PhaseAmplitude

/-! Linear combinations of expansions with arbitrary constant real part.
The amplitude cubic can be differentiated by exact interpolation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular

def blend (r l : ℝ) (f g : Tri) : Tri :=
  fun i => (r:ℂ)*f i + (l:ℂ)*g i

def blendJ (r l : ℝ) (j p : J) : J :=
  ⟨r*j.C+l*p.C, r*j.X+l*p.X, r*j.E+l*p.E, r*j.A+l*p.A, r*j.D+l*p.D, r*j.R+l*p.R⟩

def blendC (r l : ℝ) (c d : Common) : Common :=
  ⟨r*c.M+l*d.M, r*c.Us+l*d.Us, r*c.U₀+l*d.U₀, r*c.B+l*d.B, r*c.P+l*d.P, r*c.Q+l*d.Q⟩

def Expansion (f : ℝ → Tri) (m : ℝ) (j : J) (c : Common) (φ : ℝ) :=
  ∀ i : Site, EvenJ (fun t => (f t i).re) m (x j c φ i) (u j c φ i) ∧
    OddJ (fun t => (f t i).im) (y j φ i) (v j c φ i) (w j c φ i)

variable {f g : ℝ → Tri} {m n φ : ℝ} {j p : J} {c d : Common}

theorem Expansion.combine (hf : Expansion f m j c φ) (hg : Expansion g n p d φ) (r l : ℝ) :
    Expansion (fun t => blend r l (f t) (g t)) (r*m+l*n) (blendJ r l j p) (blendC r l c d) φ := by
  intro i
  simp only [blend,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  constructor
  · convert ((hf i).1.scale r).add ((hg i).1.scale l) using 1
    all_goals simp only [x,u,blendJ,blendC]; ring
  · convert ((hf i).2.scale r).add ((hg i).2.scale l) using 1
    all_goals simp only [y,v,w,blendJ,blendC]; ring

theorem Shape.perturb (hf : Shape f j c φ) (hg : ShapeChange g p d φ) (l : ℝ) :
    Shape (fun t => blend 1 l (f t) (g t)) (blendJ 1 l j p) (blendC 1 l c d) φ := by
  have he : Expansion f 1 j c φ := fun i => ⟨(hf i).real,(hf i).imag⟩
  have ho : Expansion g 0 p d φ := hg
  have h := he.combine ho 1 l
  rw [one_mul,mul_zero,add_zero] at h
  exact fun i => ⟨(h i).1,(h i).2⟩

theorem ShapeChange.plus (hf : ShapeChange f j c φ) (hg : ShapeChange g p d φ) :
    ShapeChange (fun t => f t + g t) (addJ j p) (blendC 1 1 c d) φ := by
  have he : Expansion f 0 j c φ := hf
  have ho : Expansion g 0 p d φ := hg
  have h := he.combine ho 1 1
  have hz (t : ℝ) : blend 1 1 (f t) (g t) = f t + g t := by funext i; simp [blend]
  have hl : blendJ 1 1 j p = addJ j p := by simp [blendJ,addJ]
  simp only [hz,hl,mul_zero,add_zero] at h
  exact h

def interpolate {V : Type} (m : ℝ → ℝ → V → V → V) (F : ℝ → V) :=
  m (2/3) (-1/12) (m 1 (-1) (F 1) (F (-1))) (m 1 (-1) (F 2) (F (-2)))

theorem interpolate_shape {F : ℝ → ℝ → Tri} {J' : ℝ → J} {C : ℝ → Common}
    (h : ∀ l, Shape (F l) (J' l) (C l) φ) :
    ShapeChange (fun t => interpolate blend (fun l => F l t))
      (interpolate blendJ J') (interpolate blendC C) φ := by
  have he (l : ℝ) : Expansion (F l) 1 (J' l) (C l) φ := fun i =>
    ⟨(h l i).real,(h l i).imag⟩
  have hh := ((he 1).combine (he (-1)) 1 (-1)).combine
    ((he 2).combine (he (-2)) 1 (-1)) (2/3) (-1/12)
  rw [show (2/3:ℝ)*(1*1+ -1*1)+ -1/12*(1*1+ -1*1) = 0 by norm_num] at hh
  exact hh

theorem interpolate_amp (a ε : ℝ) (j p : J) :
    interpolate blendJ (fun l => amplitude a ε (blendJ 1 l j p)) =
      amplitudeChange a ε j p := by
  simp only [interpolate,blendJ,amplitude,amplitudeChange,J.mk.injEq]
  refine ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

end TriOctagon.PhaseResponse
