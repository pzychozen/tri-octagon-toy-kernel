module

public import TriOctagon.RadialSource

/-!
# A tangential flux for the Newton kernel

For fixed x outside the profile write r = |x| and D = |x+u|. The vector
N = |u|² x − (x·u) u is tangent to each sphere about zero. Its quotient
by r (r² + x·u + r D) has divergence 1/D − 1/r inside the support.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.RadialKernel

open Stores RadialSource MomentLaw NewtonKernel PosedSource Decay Real

def N (x u : V) := dot u u • x - dot x u • u
def Q (x u : V) :=
  magnitude x * (magnitude x^2 + dot x u + magnitude x * magnitude (x+u))
def dN (x u : V) (i : Fin 3) := x i*u i - dot x u
def dQ (x u : V) (i : Fin 3) :=
  magnitude x * (x i + magnitude x * ((x i+u i)/magnitude (x+u)))

theorem tangent_N (x u : V) : dot u (N x u) = 0 := by
  simp only [N,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem orthogonal (x u : V) : dot x (N x u) = dot u u * magnitude x^2 - (dot x u)^2 := by
  rw [radius_sq]
  simp only [N,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem triangle (x u : V) :
    dot u u = magnitude (x+u)^2 - magnitude x^2 - 2*dot x u := by
  rw [radius_sq,radius_sq]
  simp only [dot,Pi.add_apply]
  ring

theorem den_pos {x u : V} (hu : magnitude u < magnitude x) : 0 < Q x u := by
  have hx : 0 < magnitude x := lt_of_le_of_lt (sqrt_nonneg _) hu
  have h := (abs_le.mp (project (unit_sq hx) u)).1
  rw [Forces.unit,Forces.dot_scale,← div_eq_inv_mul,le_div_iff₀ hx] at h
  have h₁ : 0 < magnitude x^2 + dot x u := by nlinarith
  exact mul_pos hx (add_pos_of_pos_of_nonneg h₁ (mul_nonneg hx.le (sqrt_nonneg _)))

theorem grad_axis (u : V) (i : Fin 3) : dot u (axis i) = u i := by
  fin_cases i <;> simp [axis,dot]

theorem num_rate {u : ℝ → V} {i : Fin 3} {t : ℝ} (x : V)
    (hu : HasDerivAt u (axis i) t) :
    HasDerivAt (fun s => N x (u s) i) (dN x (u t) i) t := by
  have h := (Forces.dot_rate hu hu).mul_const (x i)
  have k := (Forces.fixed_rate x hu).mul (hasDerivAt_pi.mp hu i)
  convert h.sub k using 1
  · rfl
  rw [show dot (axis i) (u t) = dot (u t) (axis i) by unfold dot; ring,grad_axis,
    grad_axis,show axis i i = 1 by simp [axis],dN]
  ring

theorem den_rate {u : ℝ → V} {i : Fin 3} {t : ℝ} (x : V)
    (hu : HasDerivAt u (axis i) t) (hp : 0 < magnitude (x+u t)) :
    HasDerivAt (fun s => Q x (u s)) (dQ x (u t) i) t := by
  have hr := Forces.radius_rate (hu.const_add x) hp
  have hk := (Forces.fixed_rate x hu).const_add (magnitude x^2)
  convert (hk.add (hr.const_mul (magnitude x))).const_mul (magnitude x) using 1
  · rfl
  rw [grad_axis,grad_axis,dQ,Pi.add_apply]

theorem trace_N (x u : V) : (∑ i, dN x u i) = -2*dot x u := by
  rw [Fin.sum_univ_three]
  simp only [dN,dot]
  ring

theorem radial_cancel (P : Profile) (x u : V) :
    (∑ i, d i P.value u * N x u i) = 0 := by
  have he : ∑ i, N x u i • axis i = N x u := by
    funext i
    simp [Finset.sum_apply,axis,Pi.single_apply]
  have ht := tangent P (tangent_N x u)
  rw [← he,map_sum] at ht
  simpa only [d,map_smul,smul_eq_mul,mul_comm] using ht

theorem contraction (x u : V) :
    (∑ i, N x u i * dQ x u i) = magnitude x * (1 + magnitude x/magnitude (x+u)) *
      (dot u u*magnitude x^2 - (dot x u)^2) := by
  rw [← orthogonal, Fin.sum_univ_three]
  have hh := tangent_N x u
  unfold dot at hh
  unfold dot dQ
  linear_combination magnitude x^2/magnitude (x+u) * hh

private theorem fraction {r D q b : ℝ} (hr : 0 < r) (hd : 0 < D)
    (hq : q = r*(r^2+b+r*D)) (h : 0 < q) :
    ((-2*b)*q - r*(1+r/D)*((D^2-r^2-2*b)*r^2 - b^2))/q^2 = 1/D - 1/r := by
  field_simp
  rw [hq]
  ring

def flow (P : Profile) (x : V) (i : Fin 3) (u : V) :=
  P.value u * N x u i / Q x u

def partialFlux (P : Profile) (x : V) (i : Fin 3) (u : V) :=
  ((d i P.value u * N x u i + P.value u * dN x u i)*Q x u -
   P.value u * N x u i * dQ x u i) / Q x u^2

theorem divergence (P : Profile) {x u : V} (hu : magnitude u < magnitude x) :
    (∑ i, partialFlux P x i u) = P.value u * (1/magnitude (x+u) - 1/magnitude x) := by
  have hr := lt_of_le_of_lt (show 0 ≤ magnitude u from sqrt_nonneg _) hu
  have hd := (sub_pos.mpr hu).trans_le (within_ball x u)
  simp only [partialFlux,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,radial_cancel,trace_N,zero_add]
  have he := fraction hr hd (show Q x u = _ from rfl) (den_pos hu)
  rw [← he]
  have hc : (∑ i, P.value u*N x u i*dQ x u i) =
      P.value u * (magnitude x * (1 + magnitude x/magnitude (x+u)) *
        ((magnitude (x+u)^2-magnitude x^2-2*dot x u)*magnitude x^2 - (dot x u)^2)) := by
    simp_rw [mul_assoc (P.value u),← Finset.mul_sum,contraction,triangle x u]
  rw [hc]
  ring

end TriOctagon.RadialKernel
