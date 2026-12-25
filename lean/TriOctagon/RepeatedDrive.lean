module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace TriOctagon.RepeatedDrive

/-- SIM02 post-update mean speeds, transcribed decimals as exact rationals.
Row zero is the inherited block. Each phase j labels S_(200c + j + 1). -/
structure Pulse where
  mean : ℚ
  first : ℚ
  peak : ℚ
  peakPhase : Fin 200
  last : ℚ

def drive (i : Fin 5) : Pulse := ![
  ⟨0.10247013031595287, 0.3307957654787316, 0.5456447096272605, 4, 0.01488668623461⟩,
  ⟨0.10394655072784488, 0.3485892680631204, 0.5364037633795802, 6, 0.016337434210734057⟩,
  ⟨0.09857875041156328, 0.34067928419554927, 0.5530683906028172, 4, 0.012879416556132884⟩,
  ⟨0.1050289779356863, 0.343664860753072, 0.5565417074320347, 4, 0.01643795133674942⟩,
  ⟨0.10053300082028677, 0.35334711406991853, 0.567208084494941, 3, 0.015128603885987843⟩] i

def control (i : Fin 4) : ℚ := ![
  0.008811536742933605, 0.004189443026364552, 0.002796353126318181,
  0.002105524425010416] i

theorem mean_table (i : Fin 4) :
    round (control i * 10^9) = ![8811537,4189443,2796353,2105524] i ∧
    round ((drive i.succ).mean * 10^9) = ![103946551,98578750,105028978,100533001] i ∧
    11 * control i < (drive i.succ).mean := by
  fin_cases i <;> decide +kernel

theorem trends :
    control 0 > control 1 ∧ control 1 > control 2 ∧ control 2 > control 3 ∧
    (drive 1).mean > (drive 2).mean ∧ (drive 2).mean < (drive 3).mean ∧
    (drive 3).mean > (drive 4).mean ∧
    round ((drive 2).mean * 10^5) = 9858 ∧ round ((drive 3).mean * 10^5) = 10503 := by
  decide +kernel

theorem renewed (i : Fin 4) :
    20 * (drive i.castSucc).last < (drive i.succ).first ∧
    (drive i.succ).first < (drive i.succ).peak ∧
    (drive i.succ).peakPhase.val ∈ [3,4,6] ∧
    30 * (drive i.succ).last < (drive i.succ).peak ∧
    round ((drive i.succ).peak * 10^6) = ![536404,553068,556542,567208] i := by
  fin_cases i <;> decide +kernel

def pairs (i : Fin 7) : ℕ × ℕ :=
  ![(1,0),(2,1),(3,2),(4,3),(2,0),(3,0),(4,0)] i

theorem tested :
    ([(1,0),(2,1),(3,2),(4,3),(1,0),(2,0),(3,0),(4,0)] : List (ℕ × ℕ)).eraseDups =
      List.ofFn pairs ∧ (List.ofFn pairs).length * 200 = 1400 := by
  decide +kernel

/-- Columns are independent minima, possibly attained at distinct phases. -/
structure Residual where
  pos : ℚ
  vel : ℚ
  bits : ℕ

def minima (i : Fin 7) : Residual := ![
  ⟨0.9606910174409167, 0.019373808121977372, 2⟩,
  ⟨0.7240569582392881, 0.01649108073084321, 2⟩,
  ⟨1.1220434149596006, 0.013451474266954897, 1⟩,
  ⟨1.103933548806694, 0.02318345448973179, 1⟩,
  ⟨1.5514362055015403, 0.023893472103215223, 1⟩,
  ⟨1.739793167457682, 0.021102756645177898, 1⟩,
  ⟨2.473427572098793, 0.023470967672043493, 2⟩] i

def tol : ℚ := 1 / 10^12

theorem separated (i : Fin 7) :
    tol < (minima i).pos ∧ tol < (minima i).vel ∧ 0 < (minima i).bits := by
  fin_cases i <;> decide +kernel

/-- Each single lower bound independently excludes a necessary condition for near-repeat. -/
theorem no_tested_repeat (f : Fin 7 → Fin 200 → Residual)
    (h : ∀ i j, (minima i).pos ≤ (f i j).pos ∧ (minima i).vel ≤ (f i j).vel ∧
      (minima i).bits ≤ (f i j).bits) (i : Fin 7) (j : Fin 200) :
    ¬ (f i j).pos ≤ tol ∧ ¬ (f i j).vel ≤ tol ∧ (f i j).bits ≠ 0 := by
  obtain ⟨a,b,c⟩ := h i j
  obtain ⟨x,y,z⟩ := separated i
  exact ⟨not_le_of_gt (x.trans_le a), not_le_of_gt (y.trans_le b), (z.trans_le c).ne'⟩

/-- At update 200 the incoming gates agree. The post-update speeds separate
before the reported first new switch at update 202. -/
theorem restart_control :
    (0.9853316764949968 : ℚ) > 1/2 ∧
    (4.5 : ℚ) > 0.002636728742286805 ∧
    (drive 1).first > 20 * 0.01483791419995269 ∧
    tol < 0.03433789209327948 ∧ tol < 0.3433789209327949 ∧ 200 + 1 < 202 + 1 := by
  decide +kernel

/-- Cross-arm means and bit distances at equal actual states S_200 through S_1000. -/
def cross (i : Fin 5) : Residual := ![
  ⟨0,0,0⟩,
  ⟨1.2767365186073842, 0.016633132104747615, 0⟩,
  ⟨1.8250983384391484, 0.014924064932693793, 0⟩,
  ⟨2.534525751911411, 0.016701120766477087, 0⟩,
  ⟨2.851057951331465, 0.01589684086514079, 0⟩] i

theorem matched_boundaries (i : Fin 4) :
    (cross i.castSucc).pos < (cross i.succ).pos ∧
    tol < (cross i.succ).vel ∧ (cross i.succ).bits = 0 ∧
    round ((cross i.succ).pos * 10^6) = ![1276737,1825098,2534526,2851058] i ∧
    round ((cross i.succ).vel * 10^6) = ![16633,14924,16701,15897] i := by
  fin_cases i <;> decide +kernel

end TriOctagon.RepeatedDrive
