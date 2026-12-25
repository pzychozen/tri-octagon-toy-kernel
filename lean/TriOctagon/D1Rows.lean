module

public import TriOctagon.D1Forcing

/-! The independent real and imaginary rows of the solved normalized
residual. No amplitude constraint is imposed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped Real

structure Rows (h u v a b f l m : ℝ) : Prop where
  proj₁ : (10-3*h)*l = -3*v
  proj₂ : (10-3*h)*m = -3*(f-u*v)
  re₁ : -12-9*u+3*√3*v = 0
  im₁ : 3*v+√3*u+12*l = 0
  re₂ : -11*a-b-√3*f-12*u-18*u^2-6*v^2+6*h*l^2-12*v*l = 0
  im₂ : 3*f+√3*(b-a)-12*v*(1+u)+12*m+12*u*l = 0
  middle : -10*b-2*a+2*√3*f-24*v^2+24*h*l^2-48*v*l = 0

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h u v a b f l m n : ℝ}

theorem reality (x : Vec) (z : Tri) (i : Site) :
    (amp x z i).re = (z i).re*(1+x i - Complex.normSq (z i)/2) +
    ((-1)*(z (i+1)).re - (z (i-1)).re - √3*((z (i+1)).im - (z (i-1)).im)
      - 4*(z i).re)/12 := by
  simp [amp,ζ,div_eq_mul_inv]; ring

theorem imaginary (x : Vec) (z : Tri) (i : Site) :
    (amp x z i).im = (z i).im*(1+x i - Complex.normSq (z i)/2) +
    ((-1)*(z (i+1)).im - (z (i-1)).im + √3*((z (i+1)).re - (z (i-1)).re)
      - 4*(z i).im)/12 := by
  simp [amp,ζ,div_eq_mul_inv]; ring

theorem row (hf : Family δ ρ r y) (hh : h ∈ rangeH) (i : Site) :
    ∀ᶠ t in 𝓝 0, amp (ray t) (w (y (h,ray t))) i + W y h i t * E h (D y h i t) = 0 := by
  filter_upwards [local_ray hf hh] with t ht
  exact congrFun (congrArg Prod.fst ht.1) i

set_option maxHeartbeats 1200000 in
theorem equations (hf : Family δ ρ r y) (hh : h ∈ rangeH)
    (h0 : C (W y h 0) u v a f) (h1 : C (W y h 1) 0 (-2*v) b 0)
    (h2 : C (W y h 2) (-u) v a (-f)) (hn : J (N y h) 0 0 0 n)
    {g k j : ℝ} (hg : J (D y h 0) 0 l m g) (hk : J (D y h 1) 0 (-2*l) 0 k)
    (hj : J (D y h 2) 0 l (-m) j) : Rows h u v a b f l m := by
  obtain ⟨hp,hq⟩ := projected hf hh h0 h1 h2 hn hg hk hj
  obtain ⟨⟨_,e0⟩,⟨_,i0⟩⟩ := h0.product hg h
  obtain ⟨⟨_,e1⟩,_⟩ := h1.product hk h
  obtain ⟨_,n0⟩ := h0.intensity
  obtain ⟨_,n1⟩ := h1.intensity
  obtain ⟨_,_,r0,s0⟩ := h0
  obtain ⟨_,_,r1,s1⟩ := h1
  obtain ⟨_,_,r2,s2⟩ := h2
  have a0 := ((J.const 1).sub J.var).sub (n0.div 2)
  have a1 := (J.const 1).sub (n1.div 2)
  have z0 := ((((r1.scale (-1)).sub r2).sub ((s1.sub s2).scale √3)).sub (r0.scale 4)).div 12
  have y0 := ((((s1.scale (-1)).sub s2).add ((r1.sub r2).scale √3)).sub (s0.scale 4)).div 12
  have z1 := ((((r2.scale (-1)).sub r0).sub ((s2.sub s0).scale √3)).sub (r1.scale 4)).div 12
  have R := (((r0.mul a0).add z0).add e0).coeff (J.const 0) (by
    filter_upwards [row hf hh 0] with t ht
    have hR := congrArg Complex.re ht
    rw [Complex.add_re,reality,Complex.zero_re,show ray t 0 = -t by simp [ray],
      ← sub_eq_add_neg] at hR
    exact hR)
  have I := (((s0.mul a0).add y0).add i0).coeff (J.const 0) (by
    filter_upwards [row hf hh 0] with t ht
    have hI := congrArg Complex.im ht
    rw [Complex.add_im,imaginary,Complex.zero_im,show ray t 0 = -t by simp [ray],
      ← sub_eq_add_neg] at hI
    exact hI)
  have M := (((r1.mul a1).add z1).add e1).coeff (J.const 0) (by
    filter_upwards [row hf hh 1] with t ht
    have hR := congrArg Complex.re ht
    rw [Complex.add_re,reality,Complex.zero_re,show ray t 1 = 0 by simp [ray],add_zero] at hR
    exact hR)
  exact ⟨hp,hq,by linarith only [R.2.1],by linarith only [I.2.1],
    by linarith only [R.2.2.1],by linarith only [I.2.2.1],by linarith only [M.2.2.1]⟩

end TriOctagon.D1
