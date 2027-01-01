import Edges
import Progress
noncomputable section
namespace TriOctagon.DiagonalRealize
open Readouts VesicaOrigins OriginQuarter DiagonalCompass OriginParity SideCompass

def seen (z : ℝ → Triad) (p : ℝ → ℂ) (test : Triad → Prop) (v : ℂ) :=
    ∃ s ∈ arc, test (z s) ∧
      (unit (bearing (z s) (p s)) = v ∨ unit (bearing (z s) (p s)) = -v)

theorem both_polygons {z : ℝ → Triad} {p : ℝ → ℂ} (zc : ContinuousOn z arc)
    (pc : ContinuousOn p arc) (op : ∀ t ∈ arc, optimal (z t) (p t))
    (reg : ∀ t ∈ arc, plus (z t) ≠ minus (z t))
    (flip : bearing (z 1) (p 1) = -bearing (z 0) (p 0))
    (v : ℂ) (hv : ‖v‖ = 1) :
    (seen z p marked v ↔ v^8 = 1) ∧ (seen z p anyMark v ↔ v^24 = 1) := by
  have dc : ContinuousOn (fun t => bearing (z t) (p t)) arc := by
    have cm : ContinuousOn (fun t => Graph.mean (z t)) arc := by
      unfold Graph.mean Graph.total
      fun_prop
    have cb : ContinuousOn (fun t => b (z t)) arc := by
      unfold b
      fun_prop
    exact (pc.sub cm).div cb (fun t h => ((regular _).mp (reg t h)).2)
  obtain ⟨s,hs,e⟩ := every_line dc (fun t h => bearing_ne (op t h) (reg t h)) flip v hv
  have ev (a b : ℂ) (h : a=b ∨ a= -b) (n : ℕ) : a^(2*n) = b^(2*n) := by
    rw [pow_mul,pow_mul]
    rcases h with h|h <;> simp [h]
  constructor
  · constructor
    · rintro ⟨u,hu,k,f⟩
      rw [← show unit (bearing (z u) (p u))^8 = v^8 from ev _ _ f 4]
      exact (marked_iff (op u hu) (reg u hu)).mp k
    · intro h
      refine ⟨s,hs,(marked_iff (op s hs) (reg s hs)).mpr ?_,e⟩
      exact (ev _ _ e 4).trans h
  · constructor
    · rintro ⟨u,hu,k,f⟩
      rw [← show unit (bearing (z u) (p u))^24 = v^24 from ev _ _ f 12]
      exact (all_iff (op u hu) (reg u hu)).mp k
    · intro h
      refine ⟨s,hs,(all_iff (op s hs) (reg s hs)).mpr ?_,e⟩
      exact (ev _ _ e 12).trans h

open Progress

theorem solve_merger (a b w : ℂ) (ne : det b w ≠ 0) :
    a + ((-det a w / det b w : ℝ):ℂ)*b - ((-det a b / det b w : ℝ):ℂ)*w = 0 := by
  apply Complex.ext <;> simp <;> field_simp <;> unfold det <;> ring

theorem unique_merger (a b w : ℂ) (ne : det b w ≠ 0) (t d : ℝ)
    (e : a + (t:ℂ)*b - d*w = 0) :
    t = -det a w / det b w ∧ d = -det a b / det b w := by
  have m : a = (d:ℂ)*w - t*b := by linear_combination e
  rw [m,eq_div_iff ne,eq_div_iff ne]
  simp [det]
  constructor <;> ring
end TriOctagon.DiagonalRealize
