module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Int.Basic
public import TriOctagon.Shell

/-!
The regular solids in TriOcta Lab. The incidence count is conditional on
Euler's sphere identity. The cube calculations use the unscaled sign
coordinates of cube-math.js before the common orthonormal placement.
-/

@[expose] public section
namespace TriOctagon.Platonic

/-- Every face has p sides, every vertex has degree q, and each edge
is counted twice in either incidence sum. -/
def counts (p q v e f : ℕ) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ p * f = 2 * e ∧ q * v = 2 * e ∧ v + f = e + 2

variable {p q v e f : ℕ}

theorem dual (h : counts p q v e f) : counts q p f e v := by
  exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, by rw [Nat.add_comm f v, h.2.2.2.2]⟩

theorem at_most_five (h : counts p q v e f) : p ≤ 5 := by
  obtain ⟨_, hq, hf, hv, he⟩ := h
  by_contra hp
  have a := Nat.mul_le_mul_right f (show 6 ≤ p by omega)
  have b := Nat.mul_le_mul_right v hq
  omega

theorem triangles_or_degree_three (h : counts p q v e f) : p = 3 ∨ q = 3 := by
  obtain ⟨hp, hq, hf, hv, he⟩ := h
  by_cases h3 : p = 3
  · exact Or.inl h3
  right
  by_contra h4
  have a := Nat.mul_le_mul_right f (show 4 ≤ p by omega)
  have b := Nat.mul_le_mul_right v (show 4 ≤ q by omega)
  omega

/-- Both necessity and arithmetic sufficiency. No realization or
uniqueness theorem for Euclidean embeddings is assumed or claimed. -/
theorem five_rows :
    counts p q v e f ↔
      (p = 3 ∧ q = 3 ∧ v = 4 ∧ e = 6 ∧ f = 4) ∨
      (p = 4 ∧ q = 3 ∧ v = 8 ∧ e = 12 ∧ f = 6) ∨
      (p = 3 ∧ q = 4 ∧ v = 6 ∧ e = 12 ∧ f = 8) ∨
      (p = 3 ∧ q = 5 ∧ v = 12 ∧ e = 30 ∧ f = 20) ∨
      (p = 5 ∧ q = 3 ∧ v = 20 ∧ e = 30 ∧ f = 12) := by
  constructor
  · intro h
    have hp := at_most_five h
    have hq := at_most_five (dual h)
    have ht := triangles_or_degree_three h
    obtain ⟨_, _, hf, hv, he⟩ := h
    have possibilities : (p = 3 ∧ q = 3) ∨ (p = 4 ∧ q = 3) ∨
        (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by omega
    rcases possibilities with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · rintro (⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
            ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩) <;> unfold counts <;> decide

/-- Each bit selects the sign of one coordinate, least significant first. -/
def coord (i : Fin 8) (j : Fin 3) : ℤ :=
  if (i.val / 2 ^ j.val) % 2 = 0 then 1 else -1

def hand (i : Fin 8) : ℤ := coord i 0 * coord i 1 * coord i 2

def distSq (i k : Fin 8) : ℤ :=
  (coord i 0 - coord k 0)^2 + (coord i 1 - coord k 1)^2 + (coord i 2 - coord k 2)^2

theorem positive_corners : (List.finRange 8).filter (fun i => hand i == 1) = [0,3,5,6] := by
  decide +kernel

theorem opposite_hand : ∀ i : Fin 8, hand i.rev = -hand i := by
  decide +kernel

theorem same_tetrahedron : ∀ i k : Fin 8, i ≠ k → (hand i = hand k ↔ distSq i k = 8) := by
  decide +kernel

/-- A tetrahedral face centroid is the opposite cube corner scaled by one third. -/
theorem opposite_centroid : ∀ i : Fin 8, ∀ j : Fin 3,
    (((List.finRange 8).filter (fun k => hand k == hand i && k != i)).map
      (fun k => coord k j)).sum = coord i.rev j := by
  decide +kernel

/-- A cube face has one fixed coordinate. -/
def face (i : Fin 8) (axis : Fin 3) : List (Fin 8) :=
  (List.finRange 8).filter (fun k => coord k axis == coord i axis)

theorem square_size : ∀ i : Fin 8, ∀ axis : Fin 3, (face i axis).length = 4 := by
  decide +kernel

/-- Its center is on the corresponding signed coordinate axis. -/
theorem octahedral_centroid : ∀ i : Fin 8, ∀ axis j : Fin 3,
    ((face i axis).map (fun k => coord k j)).sum =
      if axis = j then 4 * coord i axis else 0 := by
  decide +kernel

/-! A unit-edge tetrahedron centered on the width-one shell. -/
noncomputable section

/-- Translate the panel coordinates to the center of the seam triangle.
The canonical panel maps are the 60° fold by `Shell.canonical_fold`. -/
def centeredPanel (i : Shell.Panel) (u z : ℝ) : Shell.Point :=
  let p := Shell.panel i u z
  (p.1, p.2.1 - Real.sqrt 3 / 6, p.2.2)

def baseZ : ℝ := -Real.sqrt 6 / 12
def north : Shell.Point := (0, Real.sqrt 3 / 3, baseZ)
def west : Shell.Point := (-1/2, -Real.sqrt 3 / 6, baseZ)
def east : Shell.Point := (1/2, -Real.sqrt 3 / 6, baseZ)
def apex : Shell.Point := (0, 0, Real.sqrt 6 / 4)

/-- Each base corner is shared by its two panels. -/
theorem seam_contacts :
    centeredPanel 0 (-1/2) baseZ = north ∧ centeredPanel 2 (1/2) baseZ = north ∧
    centeredPanel 0 (1/2) baseZ = west ∧ centeredPanel 1 (-1/2) baseZ = west ∧
    centeredPanel 1 (1/2) baseZ = east ∧ centeredPanel 2 (-1/2) baseZ = east := by
  norm_num [centeredPanel, Shell.panel, north, west, east]
  repeat' first | constructor | ring1

/-- Contacts lie strictly inside the seam segments, quite near their lower ends. -/
theorem seam_interior : |baseZ| < Shell.side / 2 := by
  have a : (141:ℝ)/100 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have b : Real.sqrt 6 < (49:ℝ)/20 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  rw [abs_lt]
  unfold Shell.side baseZ
  constructor <;> linarith [Real.sqrt_nonneg 6]

theorem apex_above_rim : 1/2 < apex.2.2 := by
  change (1:ℝ)/2 < Real.sqrt 6 / 4
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]

theorem centered_tetrahedron :
    north.1 + west.1 + east.1 + apex.1 = 0 ∧
    north.2.1 + west.2.1 + east.2.1 + apex.2.1 = 0 ∧
    north.2.2 + west.2.2 + east.2.2 + apex.2.2 = 0 := by
  simp only [north, west, east, apex, baseZ]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem six_unit_edges :
    Shell.distanceSq north west = 1 ∧ Shell.distanceSq north east = 1 ∧
    Shell.distanceSq west east = 1 ∧ Shell.distanceSq north apex = 1 ∧
    Shell.distanceSq west apex = 1 ∧ Shell.distanceSq east apex = 1 := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  simp only [Shell.distanceSq, north, west, east, apex, baseZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h3, h6]

end
end TriOctagon.Platonic
