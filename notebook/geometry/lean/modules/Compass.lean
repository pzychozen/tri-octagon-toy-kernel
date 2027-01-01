import Quarter
/-! Exchange covers the projective line. A marked pair of contrasts
can then select finitely many directions. -/
noncomputable section
namespace TriOctagon.DiagonalCompass
open Readouts OriginQuarter OriginParity
open scoped ComplexConjugate

theorem norm_unit {x : ℂ} (h : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]

theorem real_unit {x : ℂ} (hu : ‖x‖ = 1) :
    x.im = 0 ↔ x ^ 2 = 1 := by
  constructor
  · intro e
    have s := Complex.normSq_eq_norm_sq x
    rw [hu,Complex.normSq_apply,e] at s
    apply Complex.ext <;> norm_num [sq,e]
    linarith
  · intro e
    rcases sq_eq_one_iff.mp e with h|h <;> simp [h]

theorem ray_power {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    (x^n).im = 0 ↔ (unit x)^(n*2) = 1 := by
  rw [pow_mul,← real_unit (by rw [norm_pow,norm_unit hx,one_pow])]
  have h : ‖x‖ ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [unit,div_pow,← Complex.ofReal_pow,Complex.div_ofReal_im,div_eq_zero_iff]
  simp [h]

theorem line_to_pair {x v : ℂ} (hx : x ≠ 0) (hv : ‖v‖ = 1)
    (h : (x/v).im = 0) : unit x = v ∨ unit x = -v := by
  have nv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have e := (ray_power (div_ne_zero hx nv) 1).mp (by simpa using h)
  have k : unit (x/v) = unit x/v := by
    rw [unit,unit,norm_div,hv,div_one,div_right_comm]
  rw [k,one_mul] at e
  rcases sq_eq_one_iff.mp e with p|p
  · exact Or.inl ((div_eq_one_iff_eq nv).mp p)
  · right
    simpa using (div_eq_iff nv).mp p

theorem every_line {d : ℝ → ℂ} (dc : ContinuousOn d arc) (nz : ∀ t ∈ arc, d t ≠ 0)
    (flip : d 1 = -d 0) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ t ∈ arc, unit (d t) = v ∨ unit (d t) = -v := by
  have c := Complex.continuous_im.comp_continuousOn (dc.div_const v)
  have hit : ∃ t ∈ arc, (d t/v).im = 0 := by
    rcases le_total (d 0/v).im 0 with h|h
    · exact intermediate_value_Icc zero_le_one c
        (show (0:ℝ) ∈ Set.Icc (d 0/v).im (d 1/v).im by
          rw [flip,neg_div,Complex.neg_im]; exact ⟨h,neg_nonneg.mpr h⟩)
    · exact intermediate_value_Icc' zero_le_one c
        (show (0:ℝ) ∈ Set.Icc (d 1/v).im (d 0/v).im by
          rw [flip,neg_div,Complex.neg_im]; exact ⟨neg_nonpos.mpr h,h⟩)
  obtain ⟨t,ht,e⟩ := hit
  exact ⟨t,ht,line_to_pair (nz t ht) hv e⟩

theorem relative_diagonal {d : ℂ} :
    (d^2).re = 0 ↔ d.re = d.im ∨ d.re = -d.im := by
  rw [sq,Complex.mul_re,sub_eq_zero,← sq,← sq,sq_eq_sq_iff_eq_or_eq_neg]

theorem four_lines {d : ℂ} (nz : d ≠ 0) :
    ((d^2).re = 0 ∨ (d^2).im = 0) ↔ (unit d)^8 = 1 := by
  rw [← ray_power nz 4,show d^4=(d^2)^2 by ring]
  simp [sq,mul_comm]
  ring_nf
  simp [or_comm]

theorem relative_angle {x y : Triad} {p q : ℂ}
    (op : VesicaOrigins.optimal x p) (rx : VesicaOrigins.plus x ≠ VesicaOrigins.minus x)
    (oq : VesicaOrigins.optimal y q) (ry : VesicaOrigins.plus y ≠ VesicaOrigins.minus y) :
    ((shape y / shape x).re = 0 ∨ (shape y / shape x).im = 0) ↔
    (unit (bearing y q / bearing x p))^8 = 1 := by
  rw [← relative_sq op rx oq ry]
  exact four_lines (div_ne_zero (bearing_ne oq ry) (bearing_ne op rx))

end TriOctagon.DiagonalCompass
