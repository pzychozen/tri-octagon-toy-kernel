module

public import TriOctagon.ABCRoot
public import TriOctagon.M2Centre
public import TriOctagon.ABCConnection

/-! The branch now needs only unpreconditioned local enclosure data.
Continuity at a zero follows independently, including the removable end. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic BranchPatches Strip Filter Topology Set

def Raw (u : U) := ∀ i : ℕ, i < 128 → Estimates (residual u) i (record i)
variable {u : U} {i : ℕ} {x : V}

theorem zero_root (hu : Host u) (h : Raw u) (hi : i < 128)
    (ht : (0:ℝ) ∈ interval i) (hx : x ∈ domain (record i))
    (hz : residual u 0 x = 0) : x = m2 u := by
  have he : i = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact node_le (ht.1.trans (by norm_num [node]))
  subst i
  have hd := estimate_lip (pass ⟨0,hi⟩) (h 0 hi) ht hx (jet_inside hu)
  have h₀ : residual u 0 (m2 u) = 0 := by simpa [residual] using solved hu
  simp only [next,hz,h₀,map_zero,sub_zero] at hd
  exact dist_le_zero.mp (by linarith only [hd])

theorem supply_continuity (hu : Host u) (fx : FlipJet.Mu u u = u) (h : Raw u) :
    Inputs (residual u) := by
  intro i hi
  refine ⟨h i hi,?_⟩
  intro μ ht x hx hz
  rcases (within hi ht).1.eq_or_lt with e|hm
  · subst μ
    have hs := zero_root hu h hi ht hx hz
    subst x
    have hr : ContinuousWithinAt (fun b => residual u b (m2 u)) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, hz]
      exact centre_limit hu fx
    exact (continuousWithinAt_Ioi_iff_Ici.mp hr).mono (fun _ hb => (within hi hb).1)
  · exact (root_smooth hu hi hx ht hm hz).continuousAt.continuousWithinAt

theorem certified (hu : Host u) (fx : FlipJet.Mu u u = u) (h : Raw u) :
    ∃ g, Graph (residual u) g ∧ Connection u (branch u g) := connection hu fx (supply_continuity hu fx h)

theorem from_estimates : ∃! u : U, Host u ∧ FlipJet.Mu u u = u ∧
    (Raw u → ∃ g, Graph (residual u) g ∧ Connection u (branch u g)) := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := FlipJet.unique_host
  have hm := (FlipJet.host_model x).trans fx
  refine ⟨x,⟨hx,hm,certified hx hm⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact hu y ⟨hy,(FlipJet.host_model y).symm.trans fy⟩

end TriOctagon.ABC
