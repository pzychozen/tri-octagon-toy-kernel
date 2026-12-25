module

public import TriOctagon.Episode

/-!
# ACCESS-01. A finite Volterra certificate

Use s = ν t and measure the external state in units A₀/ν. In the original
weighted space, b is the unit launch vector, d the change in the drive
divided by A₀, L the unbounded part acting on the actual path, and l its
action on b. Only skew cancellation on the two strong curves is needed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Access

open Set Real Episode
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Window (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : ℝ → E
  d : ℝ → E
  L : ℝ → E
  b : E
  l : E
  unit : ‖b‖ = 1
  rate : ‖l‖ ≤ 1/2
  empty : U 0 = 0
  initial : d 0 = 0
  strong : ∀ s, HasDerivAt U (L s + (b + d s)) s
  drift : ∀ s ∈ Icc (0:ℝ) 1, ‖deriv d s‖ ≤ ‖U s‖
  regular : Differentiable ℝ d
  skew : ∀ s ∈ Icc (0:ℝ) 1, ⟪U s,L s⟫ = 0
  skew_ref : ∀ s ∈ Icc (0:ℝ) 1, ⟪U s - s • b,L s - s • l⟫ = 0

variable (w : Window E) {t : ℝ} {F B : ℝ → ℝ}

theorem drive (ht : t ∈ Icc (0:ℝ) 1) (hF : ∀ s, HasDerivAt F (B s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖w.U s‖ ≤ B s) : ‖w.d t‖ ≤ F t - F 0 := by
  have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  refine forced ht.1 w.initial (fun s => (w.regular s).hasDerivAt) hF
    (fun s h => (norm_nonneg _).trans (hb s (hs h))) ?_
  intro s h
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((w.drift s (hs h)).trans (hb s (hs h))) (norm_nonneg _))

theorem state (ht : t ∈ Icc (0:ℝ) 1) (hF : ∀ s, HasDerivAt F (B s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖w.d s‖ ≤ B s) : ‖w.U t‖ ≤ t + (F t - F 0) := by
  have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht.2
  have hd (s : ℝ) : HasDerivAt (fun s => s + F s) (1 + B s) s :=
    (hasDerivAt_id' s).add (hF s)
  rw [show t + (F t - F 0) = (t+F t) - (0 + F 0) by ring]
  refine forced (F := fun s => s + F s) (B := fun s => 1+B s) ht.1 w.empty w.strong hd
    (fun s h => by linarith [hb s (hs h), norm_nonneg (w.d s)]) ?_
  intro s h
  apply (cancellation _ _ _ (w.skew s (hs h))).trans
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [w.unit]
  exact add_le_add le_rfl (hb s (hs h))

theorem error (hF : ∀ s, HasDerivAt F (B s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖w.d s‖ ≤ B s) : ‖w.U 1 - w.b‖ ≤ F 1 - F 0 + 1/4 := by
  let V : ℝ → E := fun s => w.U s - s • w.b
  let D : ℝ → E := fun s => (w.L s - s • w.l) + (w.d s + s • w.l)
  have hv (s : ℝ) : HasDerivAt V (D s) s := by
    convert (w.strong s).sub ((hasDerivAt_id' s).smul_const w.b) using 1
    simp only [D,one_smul]
    abel
  have hd (s : ℝ) : HasDerivAt (fun u => F u + u^2/4) (B s + s/2) s := by
    convert (hF s).add (((hasDerivAt_id' s).pow 2).div_const 4) using 1
    ring
  have h : ‖V 1‖ ≤ (F 1 + 1^2/4) - (F 0 + 0^2/4) := by
    refine forced (F := fun u => F u + u^2/4) (B := fun s => B s + s/2) (by norm_num)
      (show V 0 = 0 by simp [V,w.empty]) hv hd
      (fun s hs => by linarith [hb s hs,norm_nonneg (w.d s),hs.1]) ?_
    intro s hs
    apply (cancellation _ _ _ (w.skew_ref s hs)).trans
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    linarith [hb s hs,mul_le_mul_of_nonneg_left w.rate hs.1]
  simp only [V,one_smul] at h
  linarith

theorem coarse (ht : t ∈ Icc (0:ℝ) 1) : ‖w.U t‖ ≤ t + t^2 := by
  have hc : Continuous (fun t => ‖w.U t‖) :=
    (continuous_iff_continuousAt.mpr fun t => (w.strong t).continuousAt).norm
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  let M := ‖w.U a‖
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖w.d s‖ ≤ M*s := by
    have he : ∀ u, HasDerivAt (fun x => M*x) M u :=
      fun u => by simpa using (hasDerivAt_id' u).const_mul M
    simpa using drive w hs (B := fun _ => M) he (fun _ h => hm h)
  have he (u : ℝ) : HasDerivAt (fun x => M*x^2/2) (M*u) u := by
    convert (((hasDerivAt_id' u).pow 2).const_mul M).div_const 2 using 1
    ring
  have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖w.U s‖ ≤ s + M*s^2/2 := by
    simpa using state w hs he hd
  have ha' : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
  have hb : M ≤ 2 := by
    have h : M ≤ a + M*a^2/2 := hu a ha
    linarith [ha.2,mul_le_mul_of_nonneg_left ha' (show 0 ≤ M from norm_nonneg _)]
  linarith [hu t ht,mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

theorem comparison : ‖w.U 1 - w.b‖ ≤ 8/45 + 1/4 := by
  have h₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖w.d s‖ ≤ s^2/2 + s^3/3 := by
    have he (u : ℝ) : HasDerivAt (fun x => x^2/2 + x^3/3) (u + u^2) u := by
      convert (((hasDerivAt_id' u).pow 2).div_const 2).add
        (((hasDerivAt_id' u).pow 3).div_const 3) using 1
      ring
    simpa using drive w hs he (fun _ h => coarse w h)
  have h₂ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖w.U s‖ ≤ s + (s^3/6 + s^4/12) := by
    have he (u : ℝ) : HasDerivAt (fun x => x^3/6 + x^4/12) (u^2/2 + u^3/3) u := by
      convert (((hasDerivAt_id' u).pow 3).div_const 6).add
        (((hasDerivAt_id' u).pow 4).div_const 12) using 1
      ring
    simpa using state w hs he h₁
  have h₃ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖w.d s‖ ≤ s^2/2 + s^4/24 + s^5/60 := by
    have he (u : ℝ) : HasDerivAt (fun x => x^2/2 + x^4/24 + x^5/60)
        (u+(u^3/6+u^4/12)) u := by
      convert ((((hasDerivAt_id' u).pow 2).div_const 2).add
        (((hasDerivAt_id' u).pow 4).div_const 24)).add
        (((hasDerivAt_id' u).pow 5).div_const 60) using 1
      ring
    simpa using drive w hs he h₂
  have he (u : ℝ) : HasDerivAt (fun x => x^3/6 + x^5/120 + x^6/360)
      (u^2/2 + u^4/24 + u^5/60) u := by
    convert ((((hasDerivAt_id' u).pow 3).div_const 6).add
      (((hasDerivAt_id' u).pow 5).div_const 120)).add
      (((hasDerivAt_id' u).pow 6).div_const 360) using 1
    ring
  linarith [error w he h₃]

theorem amplitude : 9/16 < ‖w.U 1‖ := by
  have h' := norm_sub_norm_le w.b (w.U 1)
  rw [w.unit,norm_sub_rev] at h'
  linarith [comparison w]

theorem factor {φ α G ν m η A : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (ha : A^2 = η^2*m*(10*G^2*sin φ^2/7))
    (hr : ν^2 = η^2*m*(8*G^2/7)*3/(2*α)) :
    A^2 / (2*ν^2) = (5/12)*(1+cos φ)*(α*(1-cos φ)) := by
  have h : ν^2*(2*α) = η^2*m*(8*G^2/7)*3 :=
    (eq_div_iff (by positivity : 2*α ≠ 0)).mp hr
  apply (div_eq_iff (by positivity : 2*ν^2 ≠ 0)).mpr
  rw [ha,show sin φ ^ 2 = 1 - cos φ ^ 2 by linarith [sin_sq_add_cos_sq φ]]
  linear_combination -5/12*(1-cos φ^2)*h

theorem access {φ α G ν m η A : ℝ} (out : ℝ → ℝ) (hν : 0 < ν) (hα : 0 < α)
    (hφ : 0 < φ) (hm : φ < π/12)
    (ha : A^2 = η^2*m*(10*G^2*sin φ^2/7))
    (hr : ν^2 = η^2*m*(8*G^2/7)*3/(2*α))
    (hs : ∀ s, out (s/ν) = A^2/(2*ν^2)*‖w.U s‖^2) :
    let C := α*(1-cos φ)
    0 < C/4 ∧ C/4 < 1053/4096*C ∧ 1053/4096*C < out (1/ν) := by
  obtain ⟨hl,hu⟩ := cos_bound hφ hm
  have hc := mul_pos hα (sub_pos.mpr hu)
  refine ⟨by linarith,by linarith,?_⟩
  rw [hs,factor hν hα ha hr]
  have he : 13/16 < 5/12*(1+cos φ) := by linarith
  have hw : (9/16:ℝ)^2 < ‖w.U 1‖^2 := by nlinarith [amplitude w]
  have hh := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hw
    (show 0 < 5/12*(1+cos φ) by linarith)) hc
  linarith [mul_lt_mul_of_pos_right he hc]

end TriOctagon.Access
