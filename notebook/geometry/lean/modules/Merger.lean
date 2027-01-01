import Edges
import SRGGap

/-! The side vector, its graph Laplacian and the actual optimizing origins.
Here the square of the Euclidean length of a three-component vector is
Readouts.intensity. The phase-space sup norm is not used for this quantity. -/
noncomputable section
namespace TriOctagon.ThreeZeros
open Native Readouts VesicaOrigins SideCompass OriginParity
open scoped ComplexConjugate

def sides (z : Triad) : Triad := fun i => if i = 0 then A z else if i = 1 then B z else C z
def G (z : Triad) := lap (sides z)
def L (z : Triad) := ‖plus z - minus z‖
def U (z : Triad) := (z 0-z 1)^2 + (z 1-z 2)^2 + (z 2-z 0)^2
def Z (z : Triad) := G z 0 + Complex.I * (G z 2 - G z 1) / Real.sqrt 3

theorem components (z : Triad) :
    G z 0 = (SRGGap.ga (A z) (B z) (C z) : ℝ) ∧
    G z 1 = (SRGGap.ga (B z) (C z) (A z) : ℝ) ∧
    G z 2 = (SRGGap.ga (C z) (A z) (B z) : ℝ) := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  have i : (2 : ZMod 3) ≠ 1 := by decide
  simp [G,Graph.lap_total,Graph.total,sides,h,i,SRGGap.ga]
  constructor
  · ring
  constructor <;> ring

theorem balance (z : Triad) : Graph.total (G z) = 0 := by
  unfold Graph.total
  obtain ⟨e,f,g⟩ := components z
  rw [e,f,g]
  unfold SRGGap.ga
  push_cast
  ring

theorem tests (z : Triad) :
    (G z 0 = 0 ↔ 2*A z = B z + C z) ∧ (G z 1 = G z 2 ↔ B z = C z) := by
  obtain ⟨e,f,g⟩ := components z
  rw [e,f,g,Complex.ofReal_eq_zero,Complex.ofReal_inj,SRGGap.equal_mean]
  refine ⟨Iff.rfl,?_⟩
  rw [← sub_eq_zero,SRGGap.diff]
  constructor <;> intro h <;> linarith

theorem intensity_energy (z : Triad) : intensity (G z) = SRGGap.energy (A z) (B z) (C z) := by
  obtain ⟨e,f,g⟩ := components z
  rw [intensity,e,f,g]
  simp [SRGGap.energy,sq,Complex.normSq_apply]

theorem side_variance (z : Triad) :
    intensity (G z) = 3*((A z-B z)^2 + (B z-C z)^2 + (C z-A z)^2) := by
  rw [intensity_energy,SRGGap.variance]

theorem side_order (z : Triad) :
    d2 z 0 1 = C z ∧ d2 z 0 2 = B z ∧ d2 z 1 2 = A z := by
  refine ⟨rfl,?_,rfl⟩
  rw [B,d2,← neg_sub (z 2) (z 0),Complex.normSq_neg]

theorem side_moment (z : Triad) : 243 * Complex.normSq (delta z) = 2 * intensity (G z) := by
  have h := asymmetry z
  obtain ⟨e,f,g⟩ := side_order z
  rw [e,f,g] at h
  rw [side_variance]
  linear_combination 3 * h

theorem moment (z : Triad) : 9 * delta z = -U z := by
  rw [delta_sides,U]
  ring

theorem origin_square {z : Triad} {p : ℂ} (h : optimal z p) :
    9 * (p - Graph.mean z)^2 = -U z := by
  have ht := ((classify z p).mp h).2
  rw [← all_roots,complete,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),
    sub_eq_zero] at ht
  rw [ht,moment]

theorem moment_energy (z : Triad) : 3 * ‖U z‖^2 = 2 * intensity (G z) := by
  rw [← side_moment,show U z = -(9 * delta z) by rw [moment,neg_neg],
    norm_neg,norm_mul,Complex.normSq_eq_norm_sq]
  norm_num
  ring

theorem gap (z : Triad) : L z ^ 4 = (2/3 : ℝ)^5 * intensity (G z) := by
  have h : plus z - minus z = 2 * offset z := by unfold plus minus; ring
  have t : Complex.normSq (delta z) = ‖offset z‖ ^ 4 := by
    rw [Complex.normSq_eq_norm_sq,← spread_square,norm_pow]
    ring
  have a := side_moment z
  rw [t] at a
  rw [L,h,norm_mul]
  norm_num
  linear_combination 16/243 * a

theorem equal_sides (z : Triad) : equisided z ↔ A z = B z ∧ B z = C z := by
  obtain ⟨e,f,g⟩ := side_order z
  rw [equisided,e,f,g]
  grind

theorem all_zero (z : Triad) : G z = 0 ↔ equisided z := by
  obtain ⟨e,f,g⟩ := components z
  rw [equal_sides]
  constructor
  · intro h
    have a := (tests z).1.mp (by rw [h]; rfl)
    have b := (tests z).2.mp (by rw [h]; rfl)
    exact ⟨by linarith,b⟩
  · rintro ⟨h,k⟩
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;> simp only [Pi.zero_apply,e,f,g,Complex.ofReal_eq_zero,
      SRGGap.ga,h,k] <;> ring

theorem two_tests (z : Triad) : (G z 0 = 0 ∧ G z 1 = G z 2) ↔ G z = 0 := by
  rw [(tests z).1,(tests z).2,all_zero,equal_sides]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨by linarith,k⟩

theorem modes (z : Triad) : G z = 0 ↔ a z = 0 ∨ b z = 0 := by
  rw [all_zero,← merger,split,factor]
  simp

theorem three_zeros (z : Triad) :
    (G z 0 = 0 ∧ G z 1 = 0 ∧ G z 2 = 0) ↔ plus z = minus z := by
  rw [merger,← all_zero]
  constructor
  · rintro ⟨h,k,p⟩
    exact (two_tests z).mp ⟨h,k.trans p.symm⟩
  · intro h
    rw [h]
    exact ⟨rfl,rfl,rfl⟩

theorem zero_gap (z : Triad) : L z = 0 ↔ G z = 0 := by
  rw [L,norm_eq_zero,sub_eq_zero,merger,← all_zero]

theorem positive_size {z : Triad} (h : G z = 0) : 0 < A z ↔ ¬ collapsed z := by
  obtain ⟨e,f⟩ := (equal_sides z).mp ((all_zero z).mp h)
  constructor
  · intro hp hc
    have h0 : A z = 0 := by simp [A,← hc.1,← hc.2]
    exact hp.ne' h0
  · intro hc
    by_contra! h0
    have h1 : A z = 0 := le_antisymm h0 (Complex.normSq_nonneg _)
    have h2 : B z = 0 := e.symm.trans h1
    have h3 : C z = 0 := f.symm.trans h2
    exact hc ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp h3),
      (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)).symm⟩

theorem positive_merger (z : Triad) :
    (∃! p, optimal z p) ↔ G z = 0 ∧ 0 < A z := by
  rw [unique_origin,← all_zero]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨h,(positive_size h).mpr hc⟩
  · rintro ⟨h,hp⟩
    exact ⟨(positive_size h).mp hp,h⟩

theorem unique_center {z : Triad} (h : G z = 0) (hp : 0 < A z) (p : ℂ) :
    optimal z p ↔ p = Graph.mean z := by
  have hc := (center z).mpr ⟨(positive_size h).mp hp,(all_zero z).mp h⟩
  constructor
  · intro op
    exact ((positive_merger z).mpr ⟨h,hp⟩).unique op hc
  · rintro rfl
    exact hc

theorem collapsed_exception (z : Triad) :
    (¬ ∃ p, optimal z p) ↔ G z = 0 ∧ A z = 0 := by
  rw [no_origin]
  constructor
  · intro h
    rw [all_zero,equal_sides]
    simp [A,B,C,← h.1,← h.2]
  · rintro ⟨h,h0⟩
    by_contra hc
    exact ((positive_size h).mpr hc).ne' h0

theorem paired (z : Triad) (h : ¬ collapsed z) :
    optimal z (plus z) ∧ optimal z (minus z) ∧
    ‖plus z - minus z‖ ^ 4 = (2/3 : ℝ)^5 * intensity (G z) :=
  ⟨(classify z _).mpr ⟨h,Or.inl rfl⟩,(classify z _).mpr ⟨h,Or.inr rfl⟩,gap z⟩

theorem gap_iff_midpoint {z : Triad} {p q : ℂ} (hp : optimal z p) (hq : optimal z q) :
    ‖p-q‖ ^ 4 = (2/3 : ℝ)^5 * intensity (G z) ↔ (p+q)/2 = Graph.mean z := by
  have flip : ‖minus z - plus z‖ = L z := by rw [L,← neg_sub (plus z),norm_neg]
  have diag (v : ℂ) :
      ‖v-v‖ ^ 4 = L z ^ 4 ↔ plus z = minus z := by
    rw [sub_self,norm_zero,zero_pow (by decide : 4 ≠ 0),eq_comm,
      pow_eq_zero_iff (by decide : 4 ≠ 0),L,norm_eq_zero,sub_eq_zero]
  rw [← gap]
  rcases ((classify z _).mp hp).2 with rfl|rfl <;>
    rcases ((classify z _).mp hq).2 with rfl|rfl
  · rw [diag,← midpoint z]
    constructor
    · intro h
      rw [h]
    · intro h
      linear_combination 2*h
  · exact iff_of_true rfl (midpoint z)
  · rw [flip,add_comm]
    exact iff_of_true rfl (midpoint z)
  · rw [diag,← midpoint z]
    constructor
    · intro h
      rw [h]
    · intro h
      linear_combination -2*h

def maximizes (z : Triad) (p : ℂ) : Prop :=
  ∀ q : ℂ, Native309.areaMean (view z q) ≤ Native309.areaMean (view z p)

theorem maximizes_iff {z : Triad} (h : ¬ collapsed z) (p : ℂ) :
    maximizes z p ↔ optimal z p := by
  have top (q : ℂ) := Native309.ceiling (view z q) (positive z h q)
  constructor
  · intro e
    have hh := e (plus z)
    rw [(paired z h).1.2] at hh
    exact ⟨positive z h p,le_antisymm (top p) hh⟩
  · intro e q
    rw [e.2]
    exact top q

theorem maximizer_gap_iff {z : Triad} {p q : ℂ} (h : ¬ collapsed z)
    (hp : maximizes z p) (hq : maximizes z q) :
    ‖p-q‖ ^ 4 = (2/3 : ℝ)^5 * intensity (G z) ↔ (p+q)/2 = Graph.mean z :=
  gap_iff_midpoint ((maximizes_iff h _).mp hp) ((maximizes_iff h _).mp hq)

theorem distinct_maximizers {z : Triad} {p q : ℂ} (h : ¬ collapsed z)
    (hp : maximizes z p) (hq : maximizes z q) (ne : p ≠ q) :
    ‖p-q‖ ^ 4 = (2/3 : ℝ)^5 * intensity (G z) := by
  apply (maximizer_gap_iff h hp hq).mpr
  rcases ((classify z _).mp ((maximizes_iff h _).mp hp)).2 with rfl|rfl <;>
    rcases ((classify z _).mp ((maximizes_iff h _).mp hq)).2 with rfl|rfl
  · exact (ne rfl).elim
  · exact midpoint z
  · rw [add_comm,VesicaOrigins.midpoint]
  · exact (ne rfl).elim

theorem Z_parts (z : Triad) :
    (Z z).re = B z + C z - 2*A z ∧ (Z z).im = Real.sqrt 3 * (B z-C z) := by
  obtain ⟨e,f,g⟩ := components z
  have h : 0 < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 ^ 2 = 3 := by norm_num
  rw [Z,e,f,g]
  simp [SRGGap.ga,Complex.div_ofReal_re,Complex.div_ofReal_im]
  constructor
  · ring
  · rw [div_eq_iff h.ne']
    linear_combination (C z - B z) * hs

theorem Z_modes (z : Triad) : Z z = 18 * V z := by
  apply Complex.ext
  · rw [(Z_parts z).1,← reV]
    norm_num
  · rw [(Z_parts z).2,← imV]
    norm_num

theorem Z_zero (z : Triad) : Z z = 0 ↔ G z = 0 := by
  rw [Z_modes,modes,V]
  simp

theorem Z_energy (z : Triad) : 3 * ‖Z z‖^2 = 2 * intensity (G z) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,(Z_parts z).1,(Z_parts z).2,
    side_variance,← sq (Real.sqrt 3 * _),mul_pow,show Real.sqrt 3 ^ 2 = 3 by norm_num]
  ring

theorem gap_from_Z (z : Triad) : L z ^ 2 = 4 / 9 * ‖Z z‖ := by
  have h : (L z ^ 2)^2 = (4 / 9 * ‖Z z‖)^2 := by
    rw [← pow_mul,show 2*2 = (4:ℕ) by decide,gap]
    linear_combination -16/243 * Z_energy z
  exact (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp h

theorem gold_ray (z : Triad) :
    ((Z z).im = 0 ∧ 0 < (Z z).re) ↔ B z = C z ∧ A z < B z := by
  rw [(Z_parts z).2,(Z_parts z).1,mul_eq_zero_iff_left (by positivity : Real.sqrt 3 ≠ 0),
    sub_eq_zero]
  constructor <;> rintro ⟨h,g⟩ <;> exact ⟨h,by linarith⟩

theorem unit_scale (y : ℂ) {r : ℝ} (h : 0 < r) :
    OriginQuarter.unit (r*y) = OriginQuarter.unit y := by
  have h0 : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [OriginQuarter.unit,OriginQuarter.unit,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.le,Complex.ofReal_mul,mul_div_mul_left _ _ h0]

theorem direction_square {z : Triad} {p : ℂ} (op : optimal z p) (h : G z ≠ 0) :
    OriginQuarter.unit (OriginQuarter.bearing z p) ^ 2 = -OriginQuarter.unit (Z z) := by
  have reg : plus z ≠ minus z := by rwa [Ne,merger,← all_zero]
  have nz := ((regular z).mp reg).2
  have hz : Z z = ((9 * Complex.normSq (b z) : ℝ):ℂ) * (-OriginQuarter.bearing z p ^ 2) := by
    rw [Z_modes,V,OriginQuarter.bearing_sq op reg,OriginParity.shape]
    push_cast
    rw [← Complex.mul_conj]
    field_simp
    ring
  have hp : 0 < 9 * Complex.normSq (b z) := by
    exact mul_pos (by norm_num) (Complex.normSq_pos.mpr nz)
  rw [hz,unit_scale _ hp,OriginQuarter.unit,OriginQuarter.unit,norm_neg,norm_pow,
    Complex.ofReal_pow,div_pow,neg_div,neg_neg]

/-- Twice the signed triangular area in the given cyclic order. -/
theorem signed_area (z : Triad) : gamma z = area (z 1 - z 0) (z 2 - z 0) := by
  simp [gamma,cA,cB,cC,area]
  ring

theorem side_area (z : Triad) :
    (A z + B z + C z)^2 = ‖Z z‖^2 + 12 * gamma z ^ 2 := by
  have he := Z_energy z
  rw [side_variance] at he
  let x := z 1 - z 0
  let y := z 2 - z 0
  have h : (A z + B z + C z)^2 =
      2*((A z-B z)^2 + (B z-C z)^2 + (C z-A z)^2) + 12*gamma z ^ 2 := by
    have ha : A z = Complex.normSq (x-y) := by
      unfold x y
      rw [sub_sub_sub_cancel_right]
      rfl
    have hc : C z = Complex.normSq x := by
      unfold x C
      rw [← neg_sub (z 0) (z 1),Complex.normSq_neg]
    rw [ha,hc,signed_area]
    change (Complex.normSq (x-y) + Complex.normSq y + Complex.normSq x)^2 =
      2*((Complex.normSq (x-y)-Complex.normSq y)^2 + (Complex.normSq y-Complex.normSq x)^2 +
        (Complex.normSq x-Complex.normSq (x-y))^2) + 12*area x y ^ 2
    simp [Complex.normSq_apply,area]
    ring
  linarith only [h,he]

theorem gap_area (z : Triad) :
    (A z + B z + C z)^2 = (9/4 * L z ^ 2)^2 + 12 * gamma z ^ 2 := by
  rw [side_area,gap_from_Z]
  ring

theorem size_nonneg (z : Triad) : 0 ≤ A z + B z + C z :=
  add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

theorem sharp_bound (z : Triad) : L z ^ 2 ≤ 4/9 * (A z + B z + C z) := by
  have h : ‖Z z‖ ≤ A z + B z + C z := by
    apply le_of_sq_le_sq _ (size_nonneg z)
    rw [side_area]
    exact le_add_of_nonneg_right (by positivity)
  rw [gap_from_Z]
  linarith

theorem sharp_iff (z : Triad) :
    L z ^ 2 = 4/9 * (A z + B z + C z) ↔ gamma z = 0 := by
  rw [gap_from_Z]
  have h := side_area z
  constructor
  · intro e
    rw [show A z+B z+C z = ‖Z z‖ by linarith only [e]] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  · intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
    rw [(sq_eq_sq₀ (size_nonneg z) (norm_nonneg _)).mp h]

end TriOctagon.ThreeZeros
