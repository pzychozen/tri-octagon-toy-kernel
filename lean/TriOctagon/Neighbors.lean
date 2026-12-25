module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tower II geometry inside an active row and at a neighbor exchange

SRG Geometry §§3–5. The selected neighbors form a fixed finite index
type. Incoming amplitudes, frequencies, clock gains and the selected
additive coefficients stay fixed along the local geometry parameter.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Neighbors
open Filter Topology

abbrev Position := Fin 3 → ℝ

def distance (x y : Position) := Real.sqrt (∑ k, (y k - x k)^2)

theorem distance_derivative (x y : ℝ → Position) (dx dy : Position) (t : ℝ)
    (hx : ∀ k, HasDerivAt (fun s => x s k) (dx k) t)
    (hy : ∀ k, HasDerivAt (fun s => y s k) (dy k) t)
    (hd : 0 < distance (x t) (y t)) :
    HasDerivAt (fun s => distance (x s) (y s))
      (∑ k, ((y t k - x t k) / distance (x t) (y t)) * (dy k - dx k)) t := by
  let f (k : Fin 3) (s : ℝ) := (y s k - x s k)^2
  let df (k : Fin 3) := 2 * (y t k - x t k) * (dy k - dx k)
  have h (k : Fin 3) (_ : k ∈ Finset.univ) : HasDerivAt (f k) (df k) t := by
    simpa [f,df,Pi.pow_def] using ((hy k).sub (hx k)).pow 2
  have h0 : 0 < ∑ k, f k t := Real.sqrt_pos.mp hd
  apply ((HasDerivAt.fun_sum h).sqrt h0.ne').congr_deriv
  change (∑ k, df k) / (2 * distance (x t) (y t)) = _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  unfold df
  ring

def matchWeight (c ω ν : ℝ) := Real.exp (-c * Real.log (ν/ω)^2)
def raw (χ δ d : ℝ) := χ / (d+δ)
def active (b a β own avg extra : ℝ) := b * (a * ((1-β)*own + β*avg) + extra)

variable {ι : Type} [Fintype ι]

def weight (u : ι → ℝ) (j : ι) := u j / ∑ k, u k
def mean (u r : ι → ℝ) := (∑ j, u j * r j) / ∑ j, u j

theorem mean_normalized (u r : ι → ℝ) : mean u r = ∑ j, weight u j * r j := by
  unfold mean weight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem homogeneous (u : ι → ℝ) (hs : (∑ j, u j) ≠ 0) (r : ℝ) :
    mean u (fun _ => r) = r := by
  rw [mean, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ hs]

theorem raw_derivative {d : ℝ → ℝ} {t d' : ℝ} (χ δ : ℝ)
    (hd : HasDerivAt d d' t) (hp : 0 < d t + δ) :
    HasDerivAt (fun s => raw χ δ (d s)) (-raw χ δ (d t) * (d'/(d t+δ))) t := by
  apply ((hasDerivAt_const t χ).div (hd.add_const δ) hp.ne').congr_deriv
  unfold raw
  field_simp
  ring

/-- ℓⱼ is the relative derivative of the shifted distance. -/
def response (u r ℓ : ι → ℝ) := -∑ j, weight u j * (r j - mean u r) * ℓ j

theorem normalized_derivative (u : ℝ → ι → ℝ) (r ℓ : ι → ℝ) (t : ℝ)
    (hu : ∀ j, HasDerivAt (fun s => u s j) (-u t j * ℓ j) t)
    (hs : 0 < ∑ j, u t j) :
    HasDerivAt (fun s => mean (u s) r) (response (u t) r ℓ) t := by
  have hnum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hu j).mul_const (r j))
  have hden := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hu j)
  apply (hnum.div hden hs.ne').congr_deriv
  unfold response weight mean
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring

theorem row_derivative (χ r : ι → ℝ) (d : ℝ → ι → ℝ) (d' : ι → ℝ) (t δ b a β own extra : ℝ)
    (hd : ∀ j, HasDerivAt (fun s => d s j) (d' j) t)
    (hp : ∀ j, 0 < d t j + δ)
    (hs : 1/10^10 < ∑ j, raw (χ j) δ (d t j)) :
    let u := fun s j => raw (χ j) δ (d s j)
    let ℓ := fun j => d' j / (d t j + δ)
    HasDerivAt (fun s => active b a β own (mean (u s) r) extra)
      (b*a*β * response (u t) r ℓ) t := by
  intro u ℓ
  have hμ := normalized_derivative u r ℓ t
    (fun j => raw_derivative (χ j) δ (hd j) (hp j)) (by linarith only [hs])
  have hbase := (hμ.const_mul β).const_add ((1-β)*own)
  exact (((hbase.const_mul a).add_const extra).const_mul b).congr_deriv (by ring)

theorem equal_response (u ℓ : ι → ℝ) (hs : 0 < ∑ j, u j) (r : ℝ) :
    response u (fun _ => r) ℓ = 0 := by
  simp [response, homogeneous u hs.ne' r]

/-! ## Two limiting rows with one candidate exchanged -/

def side (S V u r : ℝ) := (V+u*r)/(S+u)

theorem side_limit {α : Type} {l : Filter α} {s v u : α → ℝ} {S V U : ℝ}
    (hs : Tendsto s l (𝓝 S)) (hv : Tendsto v l (𝓝 V)) (hu : Tendsto u l (𝓝 U))
    (hp : 0 < S+U) (r : ℝ) :
    Tendsto (fun x => side (s x) (v x) (u x) r) l (𝓝 (side S V U r)) :=
  (hv.add (hu.mul tendsto_const_nhds)).div (hs.add hu) hp.ne'

theorem exchange_contrast {S uA uB : ℝ} (h : 0 < S)
    (ha : 0 < S+uA) (hb : 0 < S+uB) (V rA rB : ℝ) :
    side S V uB rB - side S V uA rA =
    uB/(S+uB) * (rB - V/S) - uA/(S+uA) * (rA - V/S) := by
  unfold side
  field_simp
  ring

def withCandidate (b a β own extra S V u r η : ℝ) :=
  active b a β own (side S V u r) (extra + η*r)

theorem candidate_limit {α : Type} {l : Filter α} {s v u : α → ℝ} {S V U : ℝ}
    (hs : Tendsto s l (𝓝 S)) (hv : Tendsto v l (𝓝 V)) (hu : Tendsto u l (𝓝 U))
    (hp : 1/10^10 < S+U) (b a β own extra r η : ℝ) :
    Tendsto (fun x => withCandidate b a β own extra (s x) (v x) (u x) r η) l
      (𝓝 (withCandidate b a β own extra S V U r η)) := by
  have hμ := side_limit hs hv hu (by linarith only [hp]) r
  exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hμ))).add tendsto_const_nhds)

theorem exchange_jump (b a β own extra S V uA uB rA rB ηA ηB : ℝ) :
    withCandidate b a β own extra S V uB rB ηB -
      withCandidate b a β own extra S V uA rA ηA =
    b * (a*β * (side S V uB rB - side S V uA rA) + ηB*rB - ηA*rA) := by
  unfold withCandidate active
  ring

theorem no_jump {b : ℝ} (hb : 0 < b) (a β own extra S V uA uB rA rB ηA ηB : ℝ) :
    withCandidate b a β own extra S V uB rB ηB =
      withCandidate b a β own extra S V uA rA ηA ↔
    a*β * (side S V uB rB - side S V uA rA) + ηB*rB - ηA*rA = 0 := by
  rw [← sub_eq_zero, exchange_jump, mul_eq_zero, or_iff_right hb.ne']

end TriOctagon.Neighbors
