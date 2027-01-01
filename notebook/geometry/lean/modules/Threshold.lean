import Bridge

/-! The edge of the attainable ratios at the historical onsite coefficient.
A single continuously variable, unit-modulus family suffices for the converse. -/
noncomputable section
namespace TriOctagon.Threshold309
open Native Readouts Native309 Compare309 SRGClosest SRGFourMarks

def face (c s : ℝ) : Triad := fun i =>
  if i = 0 then 1 else if i = 1 then ⟨-c,-s⟩ else ⟨-c,s⟩

def unitSites (x : Triad) : Prop := ∀ i, Complex.normSq (x i) = 1

theorem unit_intensity {x : Triad} (hx : unitSites x) : intensity x = 3 := by
  norm_num [intensity, hx 0, hx 1, hx 2]

theorem face_unit {c s : ℝ} (h : c^2+s^2=1) : unitSites (face c s) := by
  intro i
  unfold face
  split_ifs <;> norm_num [Complex.normSq_apply] <;> linarith only [h]

theorem face_square (c s : ℝ) :
    bilinear (face c s) = ((1+2*(c^2-s^2) : ℝ) : ℂ) := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  apply Complex.ext <;> norm_num [bilinear, face, hz, ho, sq, Complex.mul_re, Complex.mul_im] <;> ring

theorem realize {a : ℝ} (ha : 0 ≤ a) (ht : a ≤ 1/12) :
    ∃ x : Triad, unitSites x ∧ areaMean x = a := by
  let d := Real.sqrt (1-12*a)
  let c := Real.sqrt ((1+3*d)/4)
  let s := Real.sqrt (3*(1-d)/4)
  have hd : d^2 = 1-12*a := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ d := Real.sqrt_nonneg _
  have hl : d ≤ 1 := by nlinarith
  have hc : c^2 = (1+3*d)/4 := Real.sq_sqrt (by linarith)
  have hs : s^2 = 3*(1-d)/4 := Real.sq_sqrt (by linarith)
  have hu := face_unit (c:=c) (s:=s) (by linarith only [hc, hs])
  have hi := unit_intensity hu
  refine ⟨face c s, hu, ?_⟩
  have hb : bilinear (face c s) = ((3*d : ℝ) : ℂ) := by
    rw [face_square]
    congr 1
    linarith only [hc,hs]
  have h := gram_bilinear (face c s)
  rw [hi, hb, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, hd] at h
  rw [areaMean, hi, div_eq_iff (by norm_num)]
  linarith only [h]

/-- Any nonzero triad must respect the same lower bound. -/
theorem necessary {k u v : ℕ} (hk : 1 < k) (lt : u < v)
    {g l h : ℝ} {w : Wells 3} {x : Triad} (hx : 0 < intensity x) (hh : h ≠ 0)
    (fit : Fits k u v (1/20) g l w x h) :
    3 * (k+u+v) ≤ 50 * (v-u) := by
  rw [Fits, all_edges _ _ _ _ _ _ hx hh] at fit
  unfold Compare309.inner at fit
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hi : 0 < Compare309.inner k u v := by
    have h' : (u:ℝ) < v := by exact_mod_cast lt
    unfold Compare309.inner
    linarith only [inner_formula k u v,mul_pos hp (sub_pos.mpr h')]
  have he := mul_le_mul_of_nonneg_right (ceiling x hx) hi.le
  unfold Compare309.inner at he
  have ht : (↑(v-u : ℕ) : ℝ) = (v:ℝ)-u := Nat.cast_sub lt.le
  have hs : 3 * ((k:ℝ)+u+v) ≤ 50 * (↑(v-u : ℕ) : ℝ) := by
    rw [ht]
    apply le_of_mul_le_mul_left _ hp
    linarith only [he, fit, outer_formula k u v, inner_formula k u v]
  exact_mod_cast hs

theorem attainable {k u v : ℕ} (hk : 1 < k) (lt : u < v)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    (∃ x : Triad, unitSites x ∧ Fits k u v (1/20) g l w x h) ↔
      3 * (k+u+v) ≤ 50 * (v-u) := by
  constructor
  · rintro ⟨x,hx,hf⟩
    exact necessary hk lt (by rw [unit_intensity hx]; norm_num) hh hf
  intro hr
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hi : 0 < Compare309.inner k u v := by
    have h' : (u:ℝ) < v := by exact_mod_cast lt
    unfold Compare309.inner
    linarith only [inner_formula k u v,mul_pos hp (sub_pos.mpr h')]
  have ho := outer_pos hk u v
  let a := (2*(1/20 : ℝ)^2 * outer k u v) / Compare309.inner k u v
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : a ≤ 1/12 := by
    have hcast : 3 * ((k:ℝ)+u+v) ≤ 50 * (↑(v-u : ℕ) : ℝ) := by exact_mod_cast hr
    rw [Nat.cast_sub lt.le] at hcast
    unfold a
    rw [div_le_iff₀ hi]
    unfold Compare309.inner
    linarith only [mul_le_mul_of_nonneg_left hcast hp.le, outer_formula k u v, inner_formula k u v]
  obtain ⟨x,hx,he⟩ := realize ha ht
  refine ⟨x,hx,?_⟩
  rw [Fits, he, all_edges _ _ _ _ _ _ (by rw [unit_intensity hx]; norm_num) hh]
  exact div_mul_cancel₀ _ hi.ne'

theorem boundary {k u v : ℕ} (hk : 1 < k) (hc : Closest k u v) (lt : u < v)
    (he : k = 309) (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0)
    (x : Triad) (hx : 0 < intensity x) :
    Fits k u v (1/20) g l w x h ↔ bilinear x = 0 := by
  have e := (input_match (k:=k) (u:=u) (v:=v) (1/20) g l w h hh).mp
    ((selects hk hc lt g l w h hh).mpr he)
  rw [Fits, all_edges _ _ _ _ _ _ hx hh, e, ← saturation _ hx]
  rw [← mul_assoc, mul_left_inj' (outer_pos hk u v).ne']
  constructor <;> intro e' <;> linarith only [e']

end TriOctagon.Threshold309
