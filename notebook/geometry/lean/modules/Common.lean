import Fold

/-! Two equilateral faces of a vesica in units of R / √12.
Their centroids lie at ±i and the two circle centres at ±√3. -/
noncomputable section
namespace TriOctagon.MirrorCommon
open Readouts Native309 VesicaOrigins MirrorFold

def face (σ : ℝ) : Triad := fun j =>
  if j = 0 then ⟨-Real.sqrt 3,0⟩ else if j = 1 then ⟨0,3*σ⟩ else ⟨Real.sqrt 3,0⟩

def r2 (σ : ℝ) (p : ℂ) := p.re^2+(p.im-σ)^2
def valAt (u : ℝ) := (4+2*u)/(3*(4+u)^2)
def common (p : ℂ) := min (areaMean (view (face 1) p)) (areaMean (view (face (-1)) p))

theorem face_power (σ : ℝ) (hs : σ^2=1) (p : ℂ) :
    intensity (view (face σ) p) = 12+3*r2 σ p := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [intensity,view,face,r2,Complex.normSq_apply,hz,ho]
  linear_combination 6*hs + 2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem face_bilinear (σ : ℝ) (hs : σ^2=1) (p : ℂ) :
    bilinear (view (face σ) p) = 3*(p-⟨0,σ⟩)^2 := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  apply Complex.ext <;> norm_num [bilinear,view,face,sq,hz,ho]
  · linear_combination -6*hs + 2*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

theorem radial (σ : ℝ) (hs : σ^2=1) (p : ℂ) :
    areaMean (view (face σ) p) = valAt (r2 σ p) := by
  have h := gram_bilinear (view (face σ) p)
  rw [face_power σ hs, face_bilinear σ hs,map_mul,map_pow] at h
  have n : Complex.normSq (p-⟨0,σ⟩) = r2 σ p := by simp [Complex.normSq_apply,r2,sq]
  rw [n] at h
  norm_num at h
  have c : chiralSq (view (face σ) p) = 9*(4+2*r2 σ p) := by
    linarith only [h]
  have nn : 0 ≤ r2 σ p := by unfold r2; positivity
  rw [areaMean, face_power σ hs, c,valAt]
  field_simp
  ring

theorem drop {u : ℝ} (h : 1 < u) : valAt u < 2/25 := by
  have p : 0 < u := by linarith
  rw [valAt,div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 6*u+4 by linarith)]

theorem worst {p : ℂ} (h : p ≠ 0) : common p < 2/25 := by
  have e : 0 < p.re^2+p.im^2 := by
    have hn := Complex.normSq_nonneg p
    have hh : Complex.normSq p ≠ 0 := fun r => h (Complex.normSq_eq_zero.mp r)
    simpa [Complex.normSq_apply,sq] using (lt_of_le_of_ne hn (Ne.symm hh))
  have q : 1 < r2 1 p ∨ 1 < r2 (-1) p := by
    unfold r2
    by_contra! hh
    linarith
  rw [common,radial _ (by norm_num),radial _ (by norm_num),min_lt_iff]
  exact q.imp drop drop

theorem maximin (p : ℂ) :
    12*common p ≤ 24/25 ∧ (12*common p = 24/25 ↔ p = 0) := by
  by_cases h : p = 0
  · subst p
    rw [common,radial _ (by norm_num),radial _ (by norm_num)]
    norm_num [r2,valAt]
  · have b := worst h
    exact ⟨by linarith,iff_of_false (by linarith) h⟩

theorem hinge {p q : ℂ} {c s : ℝ} (hs : s ≠ 0) (e : front p = back c s q) :
    p = q ∧ p.im = 0 := by
  simp only [front,back,Prod.mk.injEq] at e
  have z : q.im = 0 := (mul_eq_zero.mp e.2.2.symm).resolve_left (neg_ne_zero.mpr hs)
  have y : p.im = 0 := by rw [e.2.1,z,mul_zero]
  exact ⟨Complex.ext e.1 (y.trans z.symm),y⟩

def upper (P : Point) : ℂ := ⟨P.1,P.2.1⟩
def lower (c s : ℝ) (P : Point) : ℂ := ⟨P.1,c*P.2.1-s*P.2.2⟩

theorem projection (c s : ℝ) (h : c^2+s^2=1) (P : Point) (z : ℂ) :
    dot (P-front (upper P)) (front z) = 0 ∧
    dot (P-back c s (lower c s P)) (back c s z) = 0 := by
  simp [dot,front,upper,back,lower]
  linear_combination -(c*P.2.1-s*P.2.2)*z.im*h

theorem projected (c s : ℝ) (hs : s ≠ 0) :
    let P : Point := (0,1,(1+c)/s)
    areaMean (view (face 1) (upper P)) = 1/12 ∧
    areaMean (view (face (-1)) (lower c s P)) = 1/12 := by
  dsimp only
  rw [radial _ (by norm_num),radial _ (by norm_num)]
  norm_num [valAt,r2,upper,lower,mul_div_cancel₀ _ hs]

#print axioms maximin
#print axioms projection
#print axioms projected

end TriOctagon.MirrorCommon
