module

public import TriOctagon.Recovery
public import TriOctagon.ObserverCue

/-!
NGI 22. A cone test over all surviving clock offsets.
The four scalar tests at a pin are height and its three horizontal
score differences (one redundant). Endpoints and ties are retained.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.RecoveryCone
open Recovery ObserverCue
open scoped ComplexConjugate

def area (x y : ℂ) : ℝ := (crossSum y x).im / 2

theorem common_rotation (x y u : ℂ) (hu : ‖u‖ = 1) :
    area (u*x) (u*y) = area x y := by
  rw [area, common_turn y x u hu, area]

theorem mirror_sign (x y : ℂ) : area (conj x) (conj y) = -area x y := by
  have h : crossSum (conj y) (conj x) = conj (crossSum y x) := by
    rw [crossSum, crossSum, map_mul]
  rw [area, area, h, Complex.conj_im, neg_div]

def mix (c m u : ℝ) := (1-u)*c + u*m

theorem interior (r : ℝ) (hr : 0 < r) :
    0 < r/(1+r) ∧ r/(1+r) < 1 := by
  exact ⟨div_pos hr (by linarith), (div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith)⟩

theorem normalized (c m r : ℝ) (hr : 0 < r) :
    mix c m (r/(1+r)) = (c + r*m)/(1+r) := by
  have h : 1+r ≠ 0 := by linarith
  unfold mix
  field_simp
  ring

theorem halfspace (c m r : ℝ) (hr : 0 < r) :
    0 ≤ mix c m (r/(1+r)) ↔ 0 ≤ c + r*m := by
  rw [normalized c m r hr, le_div_iff₀ (by linarith : 0 < 1+r), zero_mul]

theorem inverse (u : ℝ) (a : 0 < u) (b : u < 1) :
    ∃ r : ℝ, 0 < r ∧ r/(1+r) = u := by
  have h : 0 < 1-u := by linarith
  have hr := div_pos a h
  refine ⟨u/(1-u), hr, (div_eq_iff (by linarith : 1+u/(1-u) ≠ 0)).mpr ?_⟩
  field_simp
  ring

theorem negative_endpoints (c m u : ℝ) (hc : c < 0) (hm : m < 0)
    (a : 0 ≤ u) (b : u ≤ 1) : mix c m u < 0 := by
  unfold mix
  rcases lt_or_eq_of_le b with h|h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) hc)
      (mul_nonpos_of_nonneg_of_nonpos a hm.le)
  · simpa [h] using hm

/-- A single shared u must pass every test at the same offset. -/
abbrev Tests := Fin 12 → Fin 3 → Fin 4 → ℝ

def candidates (offsets : Set (Fin 12)) (c m : Tests) (d : Fin 3) : Set (Fin 3) :=
  {j | j ≠ d ∧ ∃ o ∈ offsets, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
    ∀ i, 0 ≤ mix (c o j i) (m o j i) u}

theorem retained (offsets : Set (Fin 12)) (c m : Tests) (o : Fin 12) (j : Fin 3)
    (p : Bool) (r : ℝ) (ho : o ∈ offsets) (hr : 0 < r)
    (valid : ∀ i, 0 ≤ c o j i + r * m o j i) :
    j ∈ candidates offsets c m (down j p) :=
  ⟨(skips_source j p).symm, o, ho, r/(1+r), (interior r hr).1.le, (interior r hr).2.le,
    fun i => (halfspace _ _ _ hr).mpr (valid i)⟩

theorem singleton_sound (offsets : Set (Fin 12)) (c m : Tests) (o : Fin 12) (j k : Fin 3)
    (p : Bool) (r : ℝ) (ho : o ∈ offsets) (hr : 0 < r)
    (valid : ∀ i, 0 ≤ c o j i + r * m o j i)
    (unique : candidates offsets c m (down j p) = {k}) :
    j = k ∧ signAt k (down j p) = p := by
  have h := retained offsets c m o j p r ho hr valid
  rw [unique, Set.mem_singleton_iff] at h
  exact ⟨h, by rw [← h, read_sign]⟩

theorem refine_offsets (s t : Set (Fin 12)) (h : s ⊆ t) (c m : Tests) (d : Fin 3) :
    candidates s c m d ⊆ candidates t c m d := by
  rintro j ⟨hd, o, ho, u, hu⟩
  exact ⟨hd, o, h ho, u, hu⟩

/-- Closing the segment is conservative. A boundary-only witness can
    pass even if every positive ray coefficient fails. -/
theorem endpoint_only : mix 0 (-1) 0 = 0 ∧
    ∀ r : ℝ, 0 < r → mix 0 (-1) (r/(1+r)) < 0 := by
  refine ⟨by simp [mix], fun r hr => ?_⟩
  rw [normalized _ _ _ hr]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end TriOctagon.RecoveryCone
