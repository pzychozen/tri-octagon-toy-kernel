module

public import TriOctagon.ConeExclusion
public import TriOctagon.FourierBox

/-! # GM03. The Fourier trial is outside the PHASE reconstruction domain. -/

@[expose] public section
noncomputable section
namespace TriOctagon.FourierDomain
open Bearings Real

def radial (x y : ℂ) : ℝ := x.re*y.re + x.im*y.im
def area (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

theorem narrow {q : Native.State 3} (hq : Admitted q) (i j : ZMod 3) :
    area (q i) (q j) ^ 2 < radial (q i) (q j) ^ 2 := by
  obtain ⟨a,ha⟩ := admitted_arc hq
  obtain ⟨s,⟨hs,hs'⟩,h₁⟩ := ha i
  obtain ⟨t,⟨ht,ht'⟩,h₂⟩ := ha j
  have hi : 0 < ‖q i‖ := lt_of_lt_of_le (by norm_num) (amplitude hq i).1
  have hj : 0 < ‖q j‖ := lt_of_lt_of_le (by norm_num) (amplitude hq j).1
  have hp : 0 < Real.cos (2*(t-s)) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have he : Real.sin (t-s)^2 < Real.cos (t-s)^2 := by
    rw [Real.cos_two_mul] at hp
    linarith [Real.sin_sq_add_cos_sq (t-s)]
  have ha' : area (q i) (q j) = ‖q i‖ * ‖q j‖ * Real.sin (t-s) := by
    rw [area,(ConeExclusion.coords h₁).1,(ConeExclusion.coords h₁).2,
      (ConeExclusion.coords h₂).1,(ConeExclusion.coords h₂).2,Real.sin_sub]
    ring
  have hb : radial (q i) (q j) = ‖q i‖ * ‖q j‖ * Real.cos (t-s) := by
    rw [radial,(ConeExclusion.coords h₁).1,(ConeExclusion.coords h₁).2,
      (ConeExclusion.coords h₂).1,(ConeExclusion.coords h₂).2,Real.cos_sub]
    ring
  rw [ha',hb,mul_pow _ (Real.sin (t-s)),mul_pow _ (Real.cos (t-s))]
  exact mul_lt_mul_of_pos_left he (sq_pos_of_pos (mul_pos hi hj))

theorem separated (c : ℂ) (u v : ℝ) :
    let x := c * ((u:ℂ) * Magnetic.input 0)
    let y := c * ((v:ℂ) * Magnetic.input 1)
    area x y ^ 2 = 3 * radial x y ^ 2 := by
  intro x y
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he : area x y = √3 * radial x y := by
    norm_num [x,y,area,radial,Magnetic.input]
    ring
  rw [he,mul_pow,hs]

/-- Any real change of the three amplitudes and any common complex
factor still fail the ordinary lifted-arc test. -/
theorem exclusion (c : ℂ) (u : ZMod 3 → ℝ) :
    ¬ Admitted (fun i => c * ((u i : ℂ) * Magnetic.input i)) := by
  intro h
  have hp := narrow h 0 1
  rw [separated c (u 0) (u 1)] at hp
  nlinarith [sq_nonneg (radial (c * ((u 0 : ℂ) * Magnetic.input 0))
    (c * ((u 1 : ℂ) * Magnetic.input 1)))]

theorem path (s : ℝ) (c : ℂ) :
    ¬ Admitted (fun i => c * FourierBox.path s i) := by
  have he (i : ZMod 3) : FourierBox.path s i =
      ((1+s*(Magnetic.gain i-1) : ℝ):ℂ) * Magnetic.input i := by
    simp only [FourierBox.path,Magnetic.endpoint,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [funext he]
  exact exclusion c (fun i => 1+s*(Magnetic.gain i-1))

end TriOctagon.FourierDomain
