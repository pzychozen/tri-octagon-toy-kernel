module

public import TriOctagon.Native
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Signed channel readouts

Paper G §§2–3, GM01 (D3–D5), and the intensity split in TriOcta Lab.
The frame is fixed in channel order A, B, C. These are pointwise identities.
In particular, no equation of motion, time conservation or physical assignment
is required for a three-term decomposition.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Readouts

open scoped ComplexConjugate

abbrev Triad := ZMod 3 → ℂ

/-- Oriented area in the real–imaginary plane. -/
def area (u v : ℂ) : ℝ := u.re * v.im - v.re * u.im

theorem area_conj_mul (u v : ℂ) : area u v = (conj u * v).im := by
  simp only [area, Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

theorem area_swap (u v : ℂ) : area v u = -area u v := by
  unfold area
  ring

/-- A change of the two input channels scales area by its determinant. -/
theorem area_real_mix (u v : ℂ) (a b c d : ℝ) :
    area (a * u + b * v) (c * u + d * v) = (a * d - b * c) * area u v := by
  simp only [area, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem area_scale (u v q : ℂ) :
    area (q * u) (q * v) = Complex.normSq q * area u v := by
  simp only [area, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem area_conj (u v : ℂ) : area (conj u) (conj v) = -area u v := by
  simp only [area, Complex.conj_re, Complex.conj_im]
  ring

def cA (z : Triad) : ℝ := area (z 1) (z 2)
def cB (z : Triad) : ℝ := area (z 2) (z 0)
def cC (z : Triad) : ℝ := area (z 0) (z 1)
def gamma (z : Triad) : ℝ := cA z + cB z + cC z
def wx (z : Triad) : ℝ := cB z - (cA z + cC z) / 2
def wy (z : Triad) : ℝ := Real.sqrt 3 * (cC z - cA z) / 2
def axialSq (z : Triad) : ℝ := wx z ^ 2 + wy z ^ 2
def chiralSq (z : Triad) : ℝ := cA z ^ 2 + cB z ^ 2 + cC z ^ 2
def intensity (z : Triad) : ℝ :=
  Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2)
/-- Bilinear square, without complex conjugation. -/
def bilinear (z : Triad) : ℂ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
def mirror (z : Triad) : Triad := fun j => conj (z j)

theorem common_phase (z : Triad) (q : ℂ) (hq : Complex.normSq q = 1) :
    let v : Triad := fun j => q * z j
    wx v = wx z ∧ wy v = wy z ∧ gamma v = gamma z ∧ intensity v = intensity z := by
  simp [wx, wy, gamma, cA, cB, cC, area_scale, intensity, Complex.normSq_mul, hq]

theorem mirror_signed (z : Triad) :
    wx (mirror z) = -wx z ∧ wy (mirror z) = -wy z ∧ gamma (mirror z) = -gamma z := by
  simp only [wx, wy, gamma, cA, cB, cC, mirror, area_conj]
  constructor
  · ring
  constructor <;> ring

theorem mirror_squared (z : Triad) :
    axialSq (mirror z) = axialSq z ∧ gamma (mirror z) ^ 2 = gamma z ^ 2 ∧
    intensity (mirror z) = intensity z ∧
    Complex.normSq (bilinear (mirror z)) = Complex.normSq (bilinear z) := by
  obtain ⟨hx, hy, hg⟩ := mirror_signed z
  have hb : bilinear (mirror z) = conj (bilinear z) := by
    simp [bilinear, mirror]
  rw [hb, Complex.normSq_conj, hg, neg_sq]
  unfold axialSq
  rw [hx, hy, neg_sq, neg_sq]
  simp [intensity, mirror]

private theorem sqrt3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The two displayed components and the hidden sum recover the signed triple. -/
theorem reconstruct (z : Triad) :
    cA z = (gamma z - wx z - Real.sqrt 3 * wy z) / 3 ∧
    cB z = (gamma z + 2 * wx z) / 3 ∧
    cC z = (gamma z - wx z + Real.sqrt 3 * wy z) / 3 := by
  unfold gamma wx wy
  have h := congrArg (fun x : ℝ => x * (cC z - cA z)) sqrt3sq
  constructor
  · linarith only [h]
  constructor
  · ring
  · linarith only [h]

theorem same_readouts_iff (u v : Triad) :
    (wx u = wx v ∧ wy u = wy v ∧ gamma u = gamma v) ↔
    (cA u = cA v ∧ cB u = cB v ∧ cC u = cC v) := by
  constructor
  · rintro ⟨hx, hy, hg⟩
    obtain ⟨ha, hb, hc⟩ := reconstruct u
    simp only [hx, hy, hg] at ha hb hc
    obtain ⟨h1, h2, h3⟩ := reconstruct v
    exact ⟨ha.trans h1.symm, hb.trans h2.symm, hc.trans h3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [wx, wy, gamma, h1, h2, h3, and_self]

theorem axial_accounting (z : Triad) :
    3 * chiralSq z = 2 * axialSq z + gamma z ^ 2 := by
  unfold chiralSq axialSq gamma wx wy
  rw [div_pow (Real.sqrt 3 * _) 2 2, mul_pow (Real.sqrt 3), sqrt3sq]
  ring

/-- Gram determinant in the real and imaginary channel columns. -/
theorem gram (z : Triad) :
    chiralSq z =
    ((z 0).re ^ 2 + (z 1).re ^ 2 + (z 2).re ^ 2) *
    ((z 0).im ^ 2 + (z 1).im ^ 2 + (z 2).im ^ 2) -
    ((z 0).re * (z 0).im + (z 1).re * (z 1).im + (z 2).re * (z 2).im) ^ 2 := by
  unfold chiralSq cA cB cC area
  ring

theorem gram_bilinear (z : Triad) :
    intensity z ^ 2 = Complex.normSq (bilinear z) + 4 * chiralSq z := by
  rw [gram]
  simp only [intensity, bilinear, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    sq, Complex.mul_re, Complex.mul_im]
  ring

/-- The unnormalized formula remains true at the origin. -/
theorem intensity_split (z : Triad) :
    intensity z ^ 2 = 8 * axialSq z / 3 + 4 * gamma z ^ 2 / 3 +
      Complex.normSq (bilinear z) := by
  linarith only [axial_accounting z, gram_bilinear z]

theorem shares_sum (z : Triad) (h : 0 < intensity z) :
    8 * axialSq z / (3 * intensity z ^ 2) + 4 * gamma z ^ 2 / (3 * intensity z ^ 2) +
      Complex.normSq (bilinear z) / intensity z ^ 2 = 1 := by
  have h0 := h.ne'
  field_simp
  linarith only [intensity_split z]

theorem axial_bound (z : Triad) : axialSq z ≤ 3 * intensity z ^ 2 / 8 := by
  linarith only [intensity_split z, sq_nonneg (gamma z), Complex.normSq_nonneg (bilinear z)]

theorem axial_equality (z : Triad) :
    axialSq z = 3 * intensity z ^ 2 / 8 ↔ (bilinear z = 0 ∧ gamma z = 0) := by
  constructor
  · intro h
    have hb := Complex.normSq_nonneg (bilinear z)
    have hnorm : Complex.normSq (bilinear z) = 0 := by
      linarith only [h, hb, sq_nonneg (gamma z), intensity_split z]
    have hg : gamma z ^ 2 = 0 := by
      linarith only [h, hnorm, intensity_split z]
    exact ⟨Complex.normSq_eq_zero.mp hnorm, sq_eq_zero_iff.mp hg⟩
  · rintro ⟨hb, hg⟩
    have he := intensity_split z
    rw [hb, hg, map_zero] at he
    linarith only [he]

/-- Equality at (1,1,i√2), in the chosen frame. -/
def sharpExample (j : ZMod 3) : ℂ := if j = 2 then ⟨0, Real.sqrt 2⟩ else 1

theorem sharp_example : intensity sharpExample = 4 ∧ axialSq sharpExample = 6 := by
  have h0 : (0 : ZMod 3) ≠ 2 := by decide
  have h1 : (1 : ZMod 3) ≠ 2 := by decide
  have hi : intensity sharpExample = 4 := by
    norm_num [intensity, sharpExample, Complex.normSq_apply, h0, h1]
  have hg : gamma sharpExample = 0 := by
    norm_num [gamma, cA, cB, cC, area, sharpExample, h0, h1]
  have hb : bilinear sharpExample = 0 := by
    apply Complex.ext
    · norm_num [bilinear, sharpExample, sq, Complex.mul_re, h0, h1]
    · norm_num [bilinear, sharpExample, sq, Complex.mul_im, h0, h1]
  refine ⟨hi, ?_⟩
  rw [(axial_equality sharpExample).mpr ⟨hb, hg⟩, hi]
  norm_num

/-- A signed first-harmonic Fourier entrance up to positive global scaling. -/
def hiddenExample (j : ZMod 3) : ℂ :=
  if j = 0 then 1 else ⟨-1/2, if j = 1 then -Real.sqrt 3 / 2 else Real.sqrt 3 / 2⟩

theorem hidden_example :
    wx hiddenExample = 0 ∧ wy hiddenExample = 0 ∧
    gamma hiddenExample = -(3 * Real.sqrt 3 / 2) ∧ gamma hiddenExample ≠ 0 := by
  have h0 : (2 : ZMod 3) ≠ 0 := by decide
  have h1 : (2 : ZMod 3) ≠ 1 := by decide
  have ha : cA hiddenExample = -Real.sqrt 3 / 2 := by
    norm_num [cA, area, hiddenExample, h0, h1]
    ring
  have hb : cB hiddenExample = -Real.sqrt 3 / 2 := by
    norm_num [cB, area, hiddenExample, h0, h1]
    ring
  have hc : cC hiddenExample = -Real.sqrt 3 / 2 := by
    norm_num [cC, area, hiddenExample]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  unfold wx wy gamma
  rw [ha, hb, hc]
  refine ⟨by ring, by ring, by ring, ?_⟩
  linarith only [hpos]

/-- Reading only the two axial components loses a nonzero channel sign. -/
theorem hidden_mirror :
    wx hiddenExample = wx (mirror hiddenExample) ∧
    wy hiddenExample = wy (mirror hiddenExample) ∧
    gamma hiddenExample ≠ gamma (mirror hiddenExample) := by
  obtain ⟨hx, hy, _, hg⟩ := hidden_example
  obtain ⟨mx, my, mg⟩ := mirror_signed hiddenExample
  rw [mx, my, mg, hx, hy]
  exact ⟨by ring, by ring, fun h => hg (by linarith only [h])⟩

/-! ## Change of total intensity in one native step -/

/-- Weighted onsite sum with site weight kᵢ − |zᵢ|². -/
def onsite (k : Native.Wells 3) (z : Triad) : ℝ :=
  (k 0 - Complex.normSq (z 0)) * Complex.normSq (z 0) +
  (k 1 - Complex.normSq (z 1)) * Complex.normSq (z 1) +
  (k 2 - Complex.normSq (z 2)) * Complex.normSq (z 2)

/-- Each unordered pair occurs exactly once. -/
def spread (z : Triad) : ℝ :=
  Complex.normSq (z 0 - z 1) + Complex.normSq (z 1 - z 2) + Complex.normSq (z 2 - z 0)

theorem step_intensity (eps g l : ℝ) (k : Native.Wells 3) (z : Triad) :
    intensity (Native.step eps g l k z) = intensity (Native.pre eps g k z) := by
  simp only [intensity, ← Complex.sq_norm, Native.norm_step]

private theorem site_budget (u v w : ℂ) (k eps g : ℝ) :
    let p := u + (eps : ℂ) * u * ((k : ℂ) - (‖u‖ : ℂ)^2) + (g : ℂ) * (v + w - 2*u)
    Complex.normSq p - Complex.normSq u =
      2 * eps * ((k - Complex.normSq u) * Complex.normSq u) +
      g * (Complex.normSq v + Complex.normSq w - 2 * Complex.normSq u -
        Complex.normSq (v - u) - Complex.normSq (u - w)) +
      Complex.normSq (p - u) := by
  have h (p : ℂ) : Complex.normSq p - Complex.normSq u =
      2 * (conj u * (p - u)).re + Complex.normSq (p - u) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  dsimp only
  rw [h]
  apply congrArg (· + _)
  rw [← Complex.ofReal_pow, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- GM01 (D4). The quadratic remainder measures the prestage increment. -/
theorem intensity_budget (eps g l : ℝ) (k : Native.Wells 3) (z : Triad) :
    intensity (Native.step eps g l k z) - intensity z =
      2 * eps * onsite k z - 2 * g * spread z + intensity (Native.pre eps g k z - z) := by
  rw [step_intensity]
  have h : (0 : ZMod 3) - 1 = 2 := by decide
  have h' : (1 : ZMod 3) + 1 = 2 := by decide
  have h'' : (2 : ZMod 3) - 1 = 1 := by decide
  have h''' : (2 : ZMod 3) + 1 = 0 := by decide
  simp only [intensity, onsite, spread, Pi.sub_apply, Native.pre, Native.lap,
    h, h', h'', h''', zero_add, sub_self]
  linarith only [site_budget (z 0) (z 2) (z 1) (k 0) eps g,
    site_budget (z 1) (z 0) (z 2) (k 1) eps g,
    site_budget (z 2) (z 1) (z 0) (k 2) eps g]

def npcWells (i : ZMod 3) : ℝ :=
  if i = 0 then 999/1000 else if i = 1 then 1 else 1001/1000

/-- GM01 (D5), including the historical λ = 1/300 as an instance. -/
theorem intensity_drift (l : ℝ) :
    intensity (Native.step (1/10) (1/60) l npcWells (fun _ => 1)) -
      intensity (fun _ => 1) = 1/50000000 := by
  rw [step_intensity]
  have h0 : (2 : ZMod 3) ≠ 0 := by decide
  have h1 : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [intensity, Native.pre, Native.lap, npcWells, h0, h1, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

/-- Conditional return law for an antiperiodic signed reading and stock Z²/2.
This supplies periods, without claiming they are least periods. -/
theorem signed_return (z : ℝ → ℝ) (T : ℝ) (anti : ∀ t, z (t + T) = -z t) :
    (∀ t, z (t + 2 * T) = z t) ∧
    (∀ t, z (t + T) ^ 2 / 2 = z t ^ 2 / 2) ∧
    (∀ t, z t ≠ 0 → z (t + T) ≠ z t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [show t + 2 * T = t + T + T by ring, anti, anti, neg_neg]
  · intro t
    rw [anti, neg_sq]
  · intro t h
    rw [anti]
    exact fun he => h (by linarith only [he])

end TriOctagon.Readouts
