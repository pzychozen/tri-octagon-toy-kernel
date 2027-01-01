import Realize
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The side comparisons already distinguish the two twelve-point sets.
The sign of an individual bearing plays no role in this distinction. -/
noncomputable section
namespace TriOctagon.TwoDials
open Readouts VesicaOrigins OriginParity OriginQuarter DiagonalCompass SideCompass DiagonalRealize

def equalSide (z : Triad) := B z = C z ∨ A z = B z ∨ A z = C z
def meanSide (z : Triad) := 2*A z = B z+C z ∨ 2*B z = A z+C z ∨ 2*C z = A z+B z

set_option maxHeartbeats 900000 in
theorem split {z : Triad} {p : ℂ} (op : optimal z p) (reg : plus z ≠ minus z) :
    (equalSide z ↔ unit (bearing z p)^12 = 1) ∧
    (meanSide z ↔ unit (bearing z p)^12 = -1) := by
  obtain ⟨c,h,r,i⟩ := contrasts op reg
  let d := bearing z p
  let x := (d^2).re
  let y := (d^2).im
  have hd : d ≠ 0 := bearing_ne op reg
  have ht : Real.sqrt 3 ≠ 0 := by positivity
  have im : (d^6).im = y*(3*x^2-y^2) := by
    rw [show d^6 = (d^2)^3 by ring]
    simp [x,y,pow_succ]
    ring
  have e : c^2*(3*x^2-y^2) = 12*(A z-B z)*(A z-C z) := by
    rw [mul_sub,← mul_pow,show c^2*(3*x^2)=3*(c*x)^2 by ring]
    dsimp [x,y,d]
    rw [← r,← i,mul_pow,show Real.sqrt 3 ^ 2 = 3 by norm_num]
    ring
  have eq : equalSide z ↔ unit d^12 = 1 := by
    have iy : c*y = Real.sqrt 3*(C z-B z) := i.symm
    rw [← ray_power hd 6,im,mul_eq_zero,
      ← mul_eq_zero_iff_left h.ne',iy,mul_eq_zero_iff_left ht,
      show 3*x^2-y^2 = 0 ↔ c^2*(3*x^2-y^2) = 0 from (mul_eq_zero_iff_left (pow_ne_zero 2 h.ne')).symm,e]
    simp only [mul_eq_zero,show (12:ℝ) ≠ 0 by norm_num,false_or,sub_eq_zero,equalSide]
    grind
  have dis : equalSide z → meanSide z → False := by
    intro a m
    have b : A z = B z ∧ B z = C z := by unfold equalSide at a; unfold meanSide at m; grind
    have v : (d^2).re = 0 := (mul_eq_zero_iff_left h.ne').mp (by rw [← r]; linarith [b.1,b.2])
    have w : (d^2).im = 0 := (mul_eq_zero_iff_left h.ne').mp (by rw [← i,b.2]; ring)
    exact pow_ne_zero 2 hd (Complex.ext v w)
  have all : equalSide z ∨ meanSide z ↔ unit d^12 = 1 ∨ unit d^12 = -1 := by
    rw [← sq_eq_one_iff,← pow_mul,← all_iff op reg]
    unfold anyMark equalSide meanSide marked
    clear * - z
    tauto
  refine ⟨eq,?_,?_⟩
  · intro m
    exact (all.mp (.inr m)).resolve_left (fun u => dis (eq.mpr u) m)
  · intro v
    exact (all.mpr (.inr v)).resolve_left (fun u => (by norm_num : (1:ℂ) ≠ -1) ((eq.mp u).symm.trans v))

/-- Over a continuous exchange both points of each observed diameter are
counted. An individual tracked point need only traverse half the rim. -/
theorem exchange {z : ℝ → Triad} {p : ℝ → ℂ} (zc : ContinuousOn z arc)
    (pc : ContinuousOn p arc) (op : ∀ t ∈ arc, optimal (z t) (p t))
    (reg : ∀ t ∈ arc, plus (z t) ≠ minus (z t))
    (flip : bearing (z 1) (p 1) = -bearing (z 0) (p 0))
    (v : ℂ) (hv : ‖v‖ = 1) :
    (seen z p equalSide v ↔ v^12 = 1) ∧ (seen z p meanSide v ↔ v^12 = -1) := by
  have evenPow (x : ℂ) (e : x = v ∨ x = -v) : x^12 = v^12 := by
    rw [show 12 = 2*6 by decide,pow_mul,pow_mul]
    rcases e with h|h <;> simp [h]
  have test (T : Triad → Prop) (c : ℂ) (h : c = 1 ∨ c = -1)
      (k : ∀ s ∈ arc, T (z s) ↔ unit (bearing (z s) (p s))^12 = c) :
      seen z p T v ↔ v^12 = c := by
    constructor
    · rintro ⟨s,hs,m,e⟩
      exact (evenPow _ e).symm.trans ((k s hs).mp m)
    · intro u
      have w : v^24 = 1 := by
        rw [show 24 = 12*2 by decide,pow_mul,u]
        exact sq_eq_one_iff.mpr h
      obtain ⟨s,hs,_,e⟩ := (both_polygons zc pc op reg flip v hv).2.mpr w
      exact ⟨s,hs,(k s hs).mpr ((evenPow _ e).trans u),e⟩
  exact ⟨test _ _ (.inl rfl) fun s hs => (split (op s hs) (reg s hs)).1,
         test _ _ (.inr rfl) fun s hs => (split (op s hs) (reg s hs)).2⟩

def dial (a : ℂ) := {x : ℂ | x^12 = a}
def step := Complex.exp (2 * Real.pi * Complex.I / (↑(24 : ℕ) : ℂ))

theorem half_step : step^12 = -1 := by
  have h : IsPrimitiveRoot step 24 := Complex.isPrimitiveRoot_exp _ (by decide)
  have e : (step^12)^2 = 1 := by rw [← pow_mul]; exact h.pow_eq_one
  exact (sq_eq_one_iff.mp e).resolve_left (fun u => (by decide : ¬ 24 ∣ 12)
    ((h.pow_eq_one_iff_dvd _).mp u))

theorem offset : dial (-1) = (fun v => step*v) '' dial 1 := by
  ext v
  change v^12 = -1 ↔ ∃ u ∈ dial 1, step*u=v
  constructor
  · intro hv
    have ns : step ≠ 0 := Complex.exp_ne_zero _
    exact ⟨v/step,show (v/step)^12=1 by rw [div_pow,half_step,hv]; norm_num,mul_div_cancel₀ v ns⟩
  · rintro ⟨u,hu,rfl⟩
    change u^12=1 at hu
    rw [mul_pow,half_step,hu,mul_one]

theorem card : (dial 1).ncard = 12 ∧ (dial (-1)).ncard = 12 := by
  have h : dial 1 = ↑(Polynomial.nthRootsFinset 12 (1:ℂ)) := by
    ext v
    exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) 1).symm
  have n : step ≠ 0 := Complex.exp_ne_zero _
  rw [offset,Set.ncard_image_of_injective _ (mul_right_injective₀ n),h,Set.ncard_coe_finset,
    (Complex.isPrimitiveRoot_exp 12 (by decide)).card_nthRootsFinset]
  exact ⟨rfl,rfl⟩

end TriOctagon.TwoDials
