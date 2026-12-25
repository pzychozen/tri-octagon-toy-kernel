module

public import TriOctagon.PhaseScaleFrame

/-! An invariant complex neighborhood. Each drift of the scaled direction is summable. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open Metric
open scoped NNReal

structure Tube (g ε φ : ℝ) where
  ψ : ℝ
  z : ℂ
  r : ℝ
  hr : 0 < r
  s : ℝ
  hs : 0 < s
  h1 : s < 1
  k : ℝ
  hk : 0 < k
  valid : ∀ p ∈ ball (origin ψ z) r, Good g ε φ p
  shrink : ∀ p ∈ ball (origin ψ z) r, ‖(step g ε p).1‖ ≤ s * ‖p.1‖
  drift : ∀ p ∈ ball (origin ψ z) r, dist (step g ε p) p ≤ k * ‖p.1‖
  obs : ∀ p ∈ ball (origin ψ z) r, ∀ t ∈ ball (origin ψ z) r,
    dist (observe φ p) (observe φ t) ≤ k * dist p t

def path (g ε φ : ℝ) (n : ℕ) (w : ℂ × ℂ) := (step g ε)^[n] (enter φ w)
def value (g ε φ : ℝ) (n : ℕ) (w : ℂ × ℂ) := observe φ (path g ε φ n w)

theorem advance (g ε φ : ℝ) (n : ℕ) (w : ℂ × ℂ) :
    path g ε φ (n+1) w = step g ε (path g ε φ n w) :=
  Function.iterate_succ_apply' _ n _

namespace Tube
variable (t : Tube g ε φ)

def a := t.k/(1-t.s)
def potential (p : P) := dist p (origin t.ψ t.z) + t.a * ‖p.1‖
def domain := {w : ℂ × ℂ | t.potential (enter φ w) < t.r}

theorem inside {p : P} (h : t.potential p < t.r) : p ∈ ball (origin t.ψ t.z) t.r := by
  have : 0 < t.a := div_pos t.hk (sub_pos.mpr t.h1)
  exact (le_add_of_nonneg_right (mul_nonneg this.le (norm_nonneg p.1))).trans_lt h

theorem decreases {p : P} (h : t.potential p < t.r) :
    t.potential (step g ε p) ≤ t.potential p := by
  have ha : 0 < t.a := div_pos t.hk (sub_pos.mpr t.h1)
  have hs : t.a*(1-t.s) = t.k := div_mul_cancel₀ _ (sub_pos.mpr t.h1).ne'
  have hm := t.inside h
  unfold potential
  have hd := dist_triangle (step g ε p) p (origin t.ψ t.z)
  have he := mul_le_mul_of_nonneg_left (t.shrink p hm) ha.le
  linarith only [hd,he,t.drift p hm,congrArg (fun x => x*‖p.1‖) hs]

variable {w : ℂ × ℂ}
theorem stays (hw : w ∈ t.domain) (n : ℕ) : path g ε φ n w ∈ ball (origin t.ψ t.z) t.r := by
  apply t.inside
  induction n with
  | zero => exact hw
  | succ n ih => rw [advance]; exact (t.decreases ih).trans_lt ih

theorem decays (hw : w ∈ t.domain) (n : ℕ) :
    ‖(path g ε φ n w).1‖ ≤ t.s^n*t.r := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    have h := t.stays hw 0
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at h
    rw [← dist_zero_right]
    exact h.1.le
  | succ n ih =>
    rw [advance,pow_succ',mul_assoc]
    exact (t.shrink _ (t.stays hw n)).trans (mul_le_mul_of_nonneg_left ih t.hs.le)

def majorant := t.k*t.k*t.r
theorem increment (hw : w ∈ t.domain) (n : ℕ) :
    dist (value g ε φ n w) (value g ε φ (n+1) w) ≤ t.majorant*t.s^n := by
  refine (t.obs _ (t.stays hw n) _ (t.stays hw (n+1))).trans ?_
  rw [advance,dist_comm]
  have e := (t.drift _ (t.stays hw n)).trans (mul_le_mul_of_nonneg_left (t.decays hw n) t.hk.le)
  exact (mul_le_mul_of_nonneg_left e t.hk.le).trans (by unfold majorant; exact le_of_eq (by ring))

theorem regular (hw : w ∈ t.domain) (n : ℕ) :
    ContDiffAt ℂ 1 (value g ε φ n) w := by
  have hc : ContDiffAt ℂ 1 (path g ε φ n) w := by
    induction n with
    | zero =>
      change ContDiffAt ℂ 1 (enter φ) w
      unfold enter
      fun_prop
    | succ n ih =>
      simp only [show path g ε φ (n+1) = step g ε ∘ path g ε φ n from funext (advance _ _ _ _)]
      exact (t.valid _ (t.stays hw n)).1.comp w ih
  exact (t.valid _ (t.stays hw n)).2.1.comp w hc

end Tube

end TriOctagon.PhaseScale
