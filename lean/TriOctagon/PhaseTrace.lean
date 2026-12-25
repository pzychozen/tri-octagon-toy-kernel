module

public import TriOctagon.AngularLimit

/-! Paper F, Appendix B. Pairwise difference powers reduced in the
actual three-channel frame, including repeated or coincident values. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real

theorem third {u v S : ℝ} (h : Table u v S) :
    u^3 = u/2 + k*S/3 := by
  linear_combination u*h.uu + k*h.uv + u*ksq

theorem fifth {u v S : ℝ} (h : Table u v S) :
    u^5 = u/4 + 5*k*S/18 + S*v/18 := by
  linear_combination (u^2+1/2)*third h + k*S/3*h.uu + S*v/3*ksq

theorem traces (φ : ℝ) :
    sum (fun i => q φ i ^ 2) = 1 ∧ sum (fun i => q φ i ^ 3) = k*sin (3*φ) ∧
    sum (fun i => q φ i ^ 4) = 1/2 ∧ sum (fun i => q φ i ^ 5) = 5*k*sin (3*φ)/6 := by
  obtain ⟨ha,hb,_⟩ := plane φ
  unfold sum at ha hb
  have hh (i : Site) : q φ i ^ 4 = (q φ i)^2/2 + k*sin (3*φ)*q φ i/3 := by
    linear_combination q φ i * third (table φ i)
  have hm : sum (fun i => q φ i ^ 2) = 1 := by
    simp only [sum,(table φ _).uu]
    linear_combination k*hb
  refine ⟨hm,?_,?_,?_⟩
  · simp only [sum,third (table φ _)]
    linear_combination ha/2
  · simp only [sum,hh]
    unfold sum at hm
    linear_combination hm/2 + k*sin (3*φ)/3*ha
  · simp only [sum,fifth (table φ _)]
    linear_combination ha/4 + sin (3*φ)/18*hb

theorem power3 (φ : ℝ) (i : Site) :
    sum (fun l => (q φ l-q φ i)^3) = -9*q φ i/2 := by
  obtain ⟨hb,hc,_⟩ := traces φ
  have ha := (plane φ).1
  unfold sum at *
  linear_combination hc - 3*q φ i*hb + 3*(q φ i)^2*ha - 3*third (table φ i)

theorem power5 (φ : ℝ) (i : Site) :
    sum (fun l => (q φ l-q φ i)^5) = -33*q φ i/4 + 3*sin (3*φ)*s φ i/2 := by
  obtain ⟨hb,hc,hd,he⟩ := traces φ
  have ha := (plane φ).1
  unfold sum at *
  linear_combination he - 5*q φ i*hd + 10*(q φ i)^2*hc - 10*(q φ i)^3*hb +
    5*(q φ i)^4*ha - 3*fifth (table φ i) + 10*k*sin (3*φ)*(table φ i).uu -
    10*third (table φ i) + 10*sin (3*φ)*s φ i*ksq

/-- The phase-only seed comparison. The oriented fifth-power projection
uses s and contributes its factor one half in front of sin(6φ). -/
theorem isolated (φ : ℝ) :
    81/40 * (3/2) * sin (3*φ) * cos (3*φ) = 243/160 * sin (6*φ) := by
  rw [show 6*φ = 2*(3*φ) by ring,sin_two_mul]
  ring

end TriOctagon.PhaseResponse
