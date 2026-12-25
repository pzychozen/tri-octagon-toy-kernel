module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-!
# GM06 C23. Saved decimal observations versus the manuscript tables

Every decimal here is a rational, including the scientific notation.
Places count positions after the point *after* applying any exponent.
The table cells are transcribed inputs, independent of numerical solvers.
-/

@[expose] public section
namespace TriOctagon.LoopTables

structure Datum where
  saved : ℚ
  printed : ℚ
  places : ℕ

/-- Rows 0–2 are the coaxial controls at z/w = 2, 4, 8. Rows 3–4 are the
three-source placement at R/w = 100, 200. Columns follow manuscript order. -/
def data (i : Fin 5) (j : Fin 3) : Datum :=
  ![![⟨0.014811812509326146, 0.0148118125093, 13⟩,
      ⟨0.016206268443859237, 0.0162062684439, 13⟩,
      ⟨0.003882085270653501, 0.00388208527065, 14⟩],
    ![⟨0.0021334137900259073, 0.00213341379003, 14⟩,
      ⟨0.0021889660361697457, 0.00218896603617, 14⟩,
      ⟨0.0001213151647079219, 0.000121315164708, 15⟩],
    ![⟨0.00027729739089886127, 0.000277297390899, 15⟩,
      ⟨0.0002791510381324716, 0.000279151038132, 15⟩,
      ⟨3.7910988971225594e-6, 0.00000379109889712, 17⟩],
    ![⟨-1.0251976124210467e-11, -1.0251976124210e-11, 24⟩,
      ⟨-1.0252192872890344e-11, -1.0252192872890e-11, 24⟩,
      ⟨2.220769078454624e-12, 2.2207690784546e-12, 25⟩],
    ![⟨-1.281517335925794e-12, -1.2815173359258e-12, 25⟩,
      ⟨-1.281524109111293e-12, -1.2815241091113e-12, 25⟩,
      ⟨1.3656205101896567e-13, 1.3656205101897e-13, 26⟩]] i j

/-- Nearest decimal, with a strict half-unit check ruling out ties. -/
def Reproduces (d : Datum) : Prop :=
  (round (d.saved * 10^d.places) : ℚ) = d.printed * 10^d.places ∧
    2 * |d.saved - d.printed| * 10^d.places < 1

theorem all_fifteen (i : Fin 5) (j : Fin 3) : Reproduces (data i j) := by
  unfold Reproduces
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Both sets of transcribed numbers satisfy their own listed difference
bounds. This comparison uses only decimal values in the two records. -/
theorem reported_bounds (i : Fin 5) :
    |(data i 0).saved - (data i 1).saved| < (data i 2).saved ∧
    |(data i 0).printed - (data i 1).printed| < (data i 2).printed := by
  fin_cases i <;> decide +kernel

/-- Coaxial single-integral and disk-flux entries, in row order. -/
def coaxChecks (i : Fin 3) : ℚ × ℚ :=
  ![(0.014811812509326129, 0.014811812509326148),
    (0.0021334137900258982, 0.0021334137900259078),
    (0.0002772973908988572, 0.0002772973908988618)] i

/-- Q02, Q03. The two independent saved estimates pass the original
absolute tolerance compared with the stored contour. -/
theorem coax_agreement (i : Fin 3) :
    let s := (data (Fin.castLE (by decide) i) 0).saved
    0 < s ∧ |s - (coaxChecks i).1| < 2e-13 ∧ |s - (coaxChecks i).2| < 2e-13 := by
  fin_cases i <;> decide +kernel

/-- The remaining saved estimates in the native rows, ordered as
64 points, 128 points, and disk flux. The table uses 256 points. -/
def nativeChecks (i : Fin 2) (j : Fin 3) : ℚ :=
  ![![-1.025197612420907e-11, -1.0251976124210213e-11, -1.0251976124209937e-11],
    ![-1.2815173359256562e-12, -1.2815173359262057e-12, -1.2815173359258206e-12]] i j

/-- Q09–Q11. The relative tolerance is scaled by the leading component. -/
theorem native_agreement (i : Fin 2) (j : Fin 3) :
    let row := data (![(3 : Fin 5),4] i)
    let s := (row 0).saved
    let h := (row 1).saved
    s < 0 ∧ (row 2).saved < |h|/3 ∧ |nativeChecks i j - s| < |h| * 1e-8 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end TriOctagon.LoopTables
