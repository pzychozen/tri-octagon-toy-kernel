module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-! The exact radial centroid diagnostic in SRG Attractor Dynamics. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Masks

def magnitude (H : ℝ) (z : ℂ) : ℝ := min (|H|/(1+z.re^2+z.im^2)) 1

def mask (G : Finset ℂ) (H τ : ℝ) := G.filter fun z => magnitude H z < τ

def centroid (M : Finset ℂ) : Option ℂ :=
  if M.Nonempty then some ((∑ z ∈ M, z) / (M.card:ℂ)) else none

theorem reflection (H : ℝ) (z : ℂ) : magnitude H (-z) = magnitude H z := by
  simp [magnitude]

theorem exact_centroid (G : Finset ℂ) (H τ : ℝ) (h : ∀ z ∈ G, -z ∈ G) :
    centroid (mask G H τ) = if (mask G H τ).Nonempty then some 0 else none := by
  let M := mask G H τ
  have hp (z : ℂ) (hz : z ∈ M) : -z ∈ M := by
    obtain ⟨hg,ht⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨h z hg,by rw [reflection]; exact ht⟩
  have hs : (∑ z ∈ M, z) = ∑ z ∈ M, -z := by
    apply Finset.sum_bij (fun z _ => -z)
    · exact hp
    · intro z _ w _ he
      exact neg_injective he
    · intro z hz
      exact ⟨-z,hp z hz,neg_neg z⟩
    · intro z _
      exact (neg_neg z).symm
  rw [Finset.sum_neg_distrib] at hs
  have hz : ∑ z ∈ M, z = 0 := by
    have hm : (2:ℂ) * (∑ z ∈ M, z) = 0 := by
      rw [two_mul,← neg_eq_iff_add_eq_zero]
      exact hs.symm
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
  simp [centroid,← show M = mask G H τ by rfl,hz]

theorem zero_drive (G : Finset ℂ) : centroid (mask G 0 0) = none := by
  simp [mask,magnitude,centroid]

end TriOctagon.Masks
