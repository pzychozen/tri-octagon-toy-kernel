module

public import TriOctagon.SRGLevelRank
public import TriOctagon.SRGShared

/-!
# Two bands separated by the preceding summit

Counting the lower band includes its own summit. The full count has a
duplicate at the last height, so the analogous correction there is zero.
-/

@[expose] public section
namespace TriOctagon.SRGTwoBands
open Finset

def width (s i : ℕ) : ℕ := (s^2-1)/i + 1 - i

variable {t i : ℕ}

theorem edge (ht : 4 ≤ t) :
    width (t+1) 1 + 6 ≤ 2 * width t 1 := by
  simp only [width, Nat.div_one, Nat.add_sub_cancel]
  have : t^2 ≥ 2*t+8 := by nlinarith
  have : (t+1)^2 = t^2 + 2*t + 1 := by ring
  omega

theorem last (ht : 1 ≤ t) :
    width t t = 0 ∧ width (t+1) t = 3 := by
  have row : (t^2-1)/t < t := (Nat.div_lt_iff_lt_mul ht).2 (by
    rw [← sq]
    have : 0 < t^2 := by positivity
    omega)
  have next : ((t+1)^2-1)/t = t+2 := by
    rw [show (t+1)^2-1 = (t+2)*t by rw [show (t+1)^2 = (t+2)*t + 1 by ring]; omega, Nat.mul_div_cancel _ ht]
  unfold width
  omega

theorem penultimate (ht : 4 ≤ t) :
    width (t+1) (t-1) ≤ 2 * width t (t-1) := by
  have p : 0 < t-1 := by omega
  have e : t-1+1=t := by omega
  have old : (t^2-1)/(t-1) = t+1 := by
    rw [show t^2-1=(t+1)*(t-1) by
      have : t^2=(t+1)*(t-1)+1 := by nlinarith
      omega, Nat.mul_div_cancel _ p]
  have new : ((t+1)^2-1)/(t-1) < t+5 :=
    (Nat.div_lt_iff_lt_mul p).2 (by
      have hsq : 0 < (t+1)^2 := by positivity
      have : (t+1)^2 ≤ (t+5)*(t-1) := by nlinarith
      omega)
  unfold width
  omega

theorem interior (p : 0 < i) (h : i+2 ≤ t) :
    width (t+1) i ≤ 2 * width t i := by
  let a := (t^2-1)/i
  let b := ((t+1)^2-1)/i
  have lo : t^2 ≤ (a+1)*i := by
    have : (t^2-1)/i < a+1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul p).1 this
    omega
  have hi : b*i ≤ (t+1)^2-1 := Nat.div_mul_le_self _ _
  have hsub : i*i+i+2*t ≤ t^2 := by nlinarith
  have hhi : b*i ≤ t^2+2*t := by rw [show (t+1)^2=t^2+2*t+1 by ring] at hi; omega
  have h1 : (b+i)*i ≤ (2*a+1)*i := by nlinarith
  have h2 : b+i ≤ 2*a+1 := Nat.le_of_mul_le_mul_right h1 p
  change b + 1 - i ≤ 2 * (a + 1 - i)
  omega

theorem middle (ht : 4 ≤ t) (hi : i ∈ Icc 2 (t-1)) :
    width (t+1) i ≤ 2 * width t i := by
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  by_cases eq : i=t-1
  · exact eq ▸ penultimate ht
  · exact interior (by omega) (by omega)

theorem decompose (ht : 4 ≤ t) (f : ℕ → ℕ) :
    ∑ i ∈ Icc 1 t, f i = f 1 + (f t + ∑ i ∈ Icc 2 (t-1), f i) := by
  have sp : Icc 1 t = insert 1 (insert t (Icc 2 (t-1))) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [sp,sum_insert (by simp; omega),sum_insert (by simp; omega)]

theorem twice_bound (ht : 4 ≤ t) :
    (∑ i ∈ Icc 1 (t+1), width (t+1) i) < 2 * ∑ i ∈ Icc 1 t, width t i := by
  have sp : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  have mid : (∑ i ∈ Icc 2 (t-1), width (t+1) i) ≤
      2 * ∑ i ∈ Icc 2 (t-1), width t i := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ hi => middle ht hi
  rw [sp,sum_insert (by simp), (last (show 1 ≤ t+1 by omega)).1,
    decompose ht, decompose ht, (last (show 1 ≤ t by omega)).1,
    (last (show 1 ≤ t by omega)).2]
  have := edge ht
  omega

open TriOctagon.SRGLevelRank TriOctagon.SRGShared

def lower (t : ℕ) := Levels (t^2-1) (term (t^2-1) t : ℝ)

def through (t : ℕ) := Levels (t^2-1) (term (t^2-1) (t+1) : ℝ)

def upper (t : ℕ) := through t \ lower t

theorem first_cut (ht : 2 ≤ t) :
    IsLeast {h : ℝ | Shared (t^2-1) h} (term (t^2-1) (t+1) : ℝ) := by
  have sq : (t^2-1)+1 = t^2 := Nat.sub_add_cancel (by nlinarith)
  have pos : 1 < t^2-1 := by nlinarith
  rw [show term (t^2-1) (t+1) = (t^2-1)+1 + (t^2-1)*t by unfold term; ring]
  exact square_least pos sq

theorem lower_size (ht : 2 ≤ t) : (lower t).ncard = D t + 1 := prev_eq_D ht

theorem through_size (ht : 2 ≤ t) : (through t).ncard = D (t+1) := rank_eq_D ht

theorem bands_total (ht : 2 ≤ t) : (lower t).ncard + (upper t).ncard = N t := by
  have pos : 0 < t^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  have small : (lower t).Finite := levels_finite pos _
  have big : (through t).Finite := levels_finite pos _
  have sub : lower t ⊆ through t := by
    rintro h ⟨p,l,a⟩
    refine ⟨p,l.trans ?_,a⟩
    exact_mod_cast (show term (t^2-1) t ≤ term (t^2-1) (t+1) by
      unfold term
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have le := Set.ncard_le_ncard sub big
  unfold upper
  rw [Set.ncard_sdiff sub small, Nat.add_sub_of_le le]
  rfl

theorem more_below (ht : 4 ≤ t) : (upper t).ncard < (lower t).ncard := by
  have h : 2 ≤ t := by omega
  have big : D (t+1) < 2 * D t := twice_bound ht
  have eq := bands_total h
  rw [rank_eq_D h,lower_size h] at eq
  rw [lower_size h]
  omega

/-- Only the step-eight member of the saturating family is bisected
by the preceding permitted summit. -/
theorem equal_bands_iff (ht : 2 ≤ t) :
    (lower t).ncard = (upper t).ncard ↔ t = 3 := by
  by_cases h : 4 ≤ t
  · exact iff_of_false (more_below h).ne' (by omega)
  have eq := bands_total ht
  rw [rank_eq_D ht,lower_size ht] at eq
  rw [lower_size ht]
  interval_cases t <;> norm_num [show D 2 = 3 by decide, show D 3 = 11 by decide,
    show D 4 = 24 by decide] at eq ⊢ <;> omega

theorem rank_and_bands (ht : 2 ≤ t) :
    N t = (t^2-1)*t ↔ (lower t).ncard = (upper t).ncard := by
  rw [rank_iff ht, equal_bands_iff ht]

/-- Exact square counts in the two bands, computed on the products
whose real square-root image is identified by levels_eq_image. -/
theorem square_counts :
    ((products 8 3).filter (fun q => q ∈ (Icc 1 33).image (fun a : ℕ => a^2))).card = 5 ∧
    ((products 8 4 \ products 8 3).filter (fun q => q ∈ (Icc 1 33).image (fun a : ℕ => a^2))).card = 2 := by
  decide

theorem radius_parity_counts :
    ((products 8 4).filter (fun q => (q-1)/8 % 2 = 0)).card = 13 ∧
    ((products 8 4).filter (fun q => (q-1)/8 % 2 = 1)).card = 11 := by
  decide

end TriOctagon.SRGTwoBands
