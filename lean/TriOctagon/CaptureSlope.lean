module

public import TriOctagon.CaptureGrid

/-! Weighted mean-value estimate over the entire convex M3 box. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CaptureSlope
open CaptureGrid
open Strip (V M In Held magnitude derivative)
open EntranceReceipt (centers weights scale)
open StripEndpoint (U scaleM3 Up)
open Matrix

def Closed (x : V) := ∀ i, In (U i) (x i * scaleM3)
def center : V := fun i => (centers i:ℝ) / scale
def width : ℝ := 1000001 / (10^6 * scale)
def Near (x y : V) (r : ℝ) := ∀ i, |y i - x i| ≤ (weights i:ℝ)*r
def Bound (f : V → V) (a : Strip.Box) (s : ℤ) (x : V) :=
  ∃ d : M, HasFDerivAt f (derivative d) x ∧ Held a s d

theorem sc : 0 < (scale:ℝ) := by norm_num [scale]
theorem wp (i : Fin 5) : (0:ℝ) < weights i := by exact_mod_cast (sizes i).1
theorem width_pos : 0 < width := by unfold width; have := sc; positivity
theorem relation : (scale:ℝ) = scaleM3 * 1024 := by norm_num [scale,scaleM3]

variable {x y : V} {r : ℝ} {a : Strip.Box} {d : M} {s : ℤ}

theorem Closed.of_up (h : Up x) : Closed x := fun i => ⟨(h i).1.le,(h i).2.le⟩

theorem Closed.bounds (h : Closed x) (i : Fin 5) :
    (U i).1 * (1024:ℝ) ≤ x i*scale ∧ x i*scale ≤ (U i).2 * (1024:ℝ) := by
  rw [relation,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (h i).1 (by norm_num),
    mul_le_mul_of_nonneg_right (h i).2 (by norm_num)⟩

theorem Closed.near (h : Closed x) : Near center x width := by
  intro i
  have hl : (10:ℝ)^6 * (centers i - (U i).1 * (1024:ℝ)) ≤ 1000001 * (weights i:ℝ) :=
    by exact_mod_cast (sizes i).2.1
  have hu : (10:ℝ)^6 * ((U i).2 * (1024:ℝ) - centers i) ≤ 1000001 * (weights i:ℝ) :=
    by exact_mod_cast (sizes i).2.2.1
  have hs := sc
  rw [center,width,abs_le]
  constructor <;> field_simp <;> linarith only [hl,hu,(h.bounds i).1,(h.bounds i).2]

theorem inside (h : Near center x (999/(1000*(scale:ℝ)))) : Up x := by
  intro i
  have hl : 999 * (weights i:ℝ) < 1000 * (centers i - (U i).1 * (1024:ℝ)) :=
    by exact_mod_cast (sizes i).2.2.2.1
  have hu : 999 * (weights i:ℝ) < 1000 * ((U i).2 * (1024:ℝ) - centers i) :=
    by exact_mod_cast (sizes i).2.2.2.2
  have hs := sc
  have hh := abs_le.mp (h i)
  unfold center at hh
  field_simp at hh
  rw [relation] at hh
  constructor <;> linarith only [hh.1,hh.2,hl,hu]

theorem center_closed : Closed center := by
  apply Closed.of_up
  apply inside
  intro i
  have hw := wp i
  have hs := sc
  rw [sub_self,abs_zero]
  positivity

theorem Closed.segment (hx : Closed x) (hy : Closed y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Closed (AffineMap.lineMap x y t) := by
  intro i
  simp only [AffineMap.lineMap_apply_module,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,mul_assoc]
  constructor
  · exact le_trans (by ring_nf; exact le_rfl : ((U i).1:ℝ) ≤ (1-t)*(U i).1+t*(U i).1)
      (add_le_add (mul_le_mul_of_nonneg_left (hx i).1 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hy i).1 ht.1))
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hy i).2 ht.1))
      (by ring_nf; exact le_rfl : (1-t)*(U i).2+t*(U i).2 ≤ ((U i).2:ℝ))

theorem weighted (hd : Held a s d) (hs : 0 < s) (i : Fin 5) :
    (∑ j, |d i j| * (weights j:ℝ)) * s ≤ CaptureGrid.row a i := by
  have ht : (0:ℝ) < s := by exact_mod_cast hs
  rw [Finset.sum_mul]
  have hw (j : Fin 5) :
      |d i j| * (weights j:ℝ) * s ≤ ((magnitude (a i j) * weights j : ℤ):ℝ) := by
    rw [mul_right_comm,Int.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (wp j).le
    rw [← abs_of_pos ht,← abs_mul,magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using (hd i j).1),
      (hd i j).2.trans (le_max_right _ _)⟩
  simpa [CaptureGrid.row,Strip.sum5,Fin.sum_univ_succ] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hw j))

theorem estimate (hd : Held a s d) (hs : 0 < s) (i : Fin 5) (h : Near x y r) (hr : 0 ≤ r) :
    |(d *ᵥ (y-x)) i| ≤ (CaptureGrid.row a i:ℝ) * r / s := by
  have ht : (0:ℝ) < s := by exact_mod_cast hs
  refine le_trans (b := (∑ j, |d i j| * (weights j:ℝ)) * r) ?_ ?_
  · rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul,Pi.sub_apply,mul_assoc]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  · apply (le_div_iff₀ ht).mpr
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (weighted hd hs i) hr

theorem along {f : V → V} (hb : ∀ z, Closed z → Bound f a s z) (hs : 0 < s)
    (hx : Closed x) (hy : Closed y) (h : Near x y r) (hr : 0 ≤ r) (i : Fin 5) :
    |f y i - f x i| ≤ (CaptureGrid.row a i:ℝ) * r / s := by
  let g := fun t : ℝ => AffineMap.lineMap x y t
  let F := fun t => f (g t) i
  let C := (CaptureGrid.row a i:ℝ) * r / s
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ z : ℝ, HasDerivAt F z t ∧ ‖z‖ ≤ C := by
    obtain ⟨D,hD,hb'⟩ := hb (g t) (hx.segment hy ht)
    have ht' : HasDerivAt g (y-x) t := AffineMap.hasDerivAt_lineMap
    refine ⟨(D *ᵥ (y-x)) i,?_,?_⟩
    · exact ((hasFDerivAt_apply i (f (g t)) (𝕜:=ℝ)).comp _ hD).comp_hasDerivAt t ht'
    · rw [Real.norm_eq_abs]
      exact estimate hb' hs i h hr
  have hk (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ C := by
    obtain ⟨z,hz,hh⟩ := hm t ht
    rw [hz.deriv]
    exact ⟨hz,hh⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=F) (f':=deriv F) (C:=C)
    (fun t ht => (hk t ht).1.hasDerivWithinAt) (fun t ht => (hk t ⟨ht.1,ht.2.le⟩).2)
  simpa [F,g,Real.norm_eq_abs] using he

end TriOctagon.CaptureSlope
