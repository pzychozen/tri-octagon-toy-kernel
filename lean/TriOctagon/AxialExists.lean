module

public import TriOctagon.AxialError

/-! The nearest-grid hypotheses used for AX01 are simultaneously
realizable. Monotonicity and sign conclusions do not require a tie rule. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid

theorem nearest_point {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ∃ y, Grid q y ∧ ∀ z, Grid q z → |y-x| ≤ |z-x| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*|x|/q)
  have hnx := (div_lt_iff₀ hq).mp hn
  let f := fun m : ℤ => (m:ℝ)*q
  let T := (Finset.Icc (-(n:ℤ)) n).image f
  classical
  let S := T.filter (Grid q)
  have hz : (0:ℝ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0,?_,by simp [f]⟩,0,0,by norm_num,by simp⟩
    rw [Finset.mem_Icc]; omega
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun t => |t-x|) ⟨0,hz⟩
  refine ⟨y,(Finset.mem_filter.mp hy).2,?_⟩
  intro z h
  have hb : |y-x| ≤ |x| := by simpa using hmin 0 hz
  rcases le_total |x| |z-x| with ha|ha
  · exact hb.trans ha
  apply hmin
  refine Finset.mem_filter.mpr ⟨?_,h⟩
  obtain ⟨m,rfl⟩ := integral h
  refine Finset.mem_image.mpr ⟨m,?_,rfl⟩
  have hh : |(m:ℝ)*q| < n*q := calc
    _ = |((m:ℝ)*q-x) + x| := by rw [sub_add_cancel]
    _ ≤ |(m:ℝ)*q-x| + |x| := abs_add_le _ _
    _ < _ := by linarith
  rw [abs_mul,abs_of_pos hq] at hh
  have hm : |m| ≤ (n:ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_right hh hq.le).le
  exact Finset.mem_Icc.mpr (abs_le.mp hm)

theorem exists_rounds {q : ℝ} (hq : 0 < q) : ∃ R, Rounds q R := by
  choose R hs hn using nearest_point hq
  exact ⟨R,hq,hs,hn⟩

theorem binary_grid : ∃ R, Rounds ((2:ℝ)⁻¹^1074) R :=
  exists_rounds (by positivity)

end TriOctagon.AxialGrid
