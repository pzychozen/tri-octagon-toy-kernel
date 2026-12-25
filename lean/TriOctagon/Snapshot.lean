module

public import TriOctagon.Coherence
public import TriOctagon.Lens

/-!
# SGO-01 snapshot fibres

Use the raw Hermitian matrix in place of its real and negative-imaginary
parts, and keep the quadrature accounting fields. Exact residuals and
constant metadata are omitted.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Snapshot
open Readouts Lens Symmetry Coherence

def record (x : Triad) :=
  (raw x, xx x, yy x, xy x, cA x, cB x, cC x, wx x, wy x, gamma x, intensity x,
    axialSq x, chiralSq x)

theorem accounting (x : Triad) :
    intensity x = xx x + yy x ∧ (bilinear x).re = xx x - yy x ∧ (bilinear x).im = 2*xy x := by
  simp only [intensity,Complex.normSq_apply,bilinear,pow_two,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,xx,yy,xy]
  exact ⟨by ring,by ring,by ring⟩

theorem phase_weight (x : Triad) (c : ℂ) : bilinear (rotate c x) = c^2 * bilinear x := by
  unfold bilinear rotate
  ring

private theorem invariant {x y : Triad} (h : raw y = raw x) :
    cA y = cA x ∧ cB y = cB x ∧ cC y = cC x ∧ intensity y = intensity x := by
  obtain ⟨c,hc,rfl⟩ := unit_link h
  have hu : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq,hc,one_pow]
  simp [cA,cB,cC,rotate,area_scale,intensity,Complex.normSq_mul,hu]

theorem record_iff (x y : Triad) :
    record y = record x ↔ raw y = raw x ∧ bilinear y = bilinear x := by
  obtain ⟨ix,rx,bx⟩ := accounting x
  obtain ⟨iy,ry,by'⟩ := accounting y
  simp only [record, Prod.mk.injEq]
  constructor
  · rintro ⟨he, hx, hy, hh, _⟩
    exact ⟨he,Complex.ext (by linarith) (by linarith)⟩
  · rintro ⟨he,hb⟩
    obtain ⟨ha,hc,hd,hi⟩ := invariant he
    have re := congrArg Complex.re hb
    have im := congrArg Complex.im hb
    refine ⟨he,by linarith,by linarith,by linarith,?_⟩
    simp [axialSq,chiralSq,gamma,wx,wy,ha,hc,hd,hi]

theorem unit_record (x : Triad) {c : ℂ} (hc : ‖c‖ = 1) :
    record (rotate c x) = record x ↔ c^2 = 1 ∨ bilinear x = 0 := by
  rw [record_iff,raw_rotate x hc,phase_weight,and_iff_right rfl]
  rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero,sub_eq_zero]

theorem sign_pair {x : Triad} (hb : bilinear x ≠ 0) (y : Triad) :
    record y = record x ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := unit_link ((record_iff x y).mp h).1
    have hs := ((unit_record x hc).mp h).resolve_right hb
    have hq : (c-1)*(c+1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hq with hlo | hhi
    · rw [sub_eq_zero.mp hlo]
      left
      funext j
      simp [rotate]
    · rw [show c = -1 by linear_combination hhi]
      right
      funext j
      simp [rotate]
  · rintro (rfl | rfl)
    · rfl
    · have hn : -x = rotate (-1) x := by funext j; simp [rotate]
      rw [hn]
      exact (unit_record _ (by norm_num : ‖(-1:ℂ)‖ = 1)).mpr (Or.inl (by norm_num))

theorem nonzero_pair {x : Triad} (hb : bilinear x ≠ 0) : x ≠ -x := by
  intro he
  have hz : x = 0 := by
    funext j
    have h := congrFun he j
    change x j = -(x j) at h
    change x j = 0
    linear_combination h/2
  exact hb (by simp [hz,bilinear])

theorem phase_circle {x : Triad} (hx : x ≠ 0) (hb : bilinear x = 0) (y : Triad) :
    record y = record x ↔ ∃! c : ℂ, ‖c‖ = 1 ∧ y = rotate c x := by
  rw [← raw_iff hx]
  constructor
  · exact fun h => ((record_iff x y).mp h).1
  · intro h
    obtain ⟨c,hc,rfl⟩ := unit_link h
    exact (unit_record _ hc).mpr (Or.inr hb)

theorem singleton (y : Triad) : record y = record 0 ↔ y = 0 := by
  rw [record_iff,raw_zero_iff]
  exact ⟨fun h => h.1,by rintro rfl; exact ⟨rfl,rfl⟩⟩

end TriOctagon.Snapshot
