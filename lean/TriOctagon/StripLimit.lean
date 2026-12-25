module

public import TriOctagon.Strip

/-! Nonsingularity, similarity estimate, and local attraction from
the input enclosure for D_Fhat at an H-exchanged quotient cycle. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Strip
open Matrix Filter Topology

theorem Held.estimate {A : Box} {s : ℤ} {m : M} (h : Held A s m)
    (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) (hr : ∀ i, (row A i : ℝ) ≤ b * s) (x : V) :
    ‖m *ᵥ x‖ ≤ b * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hp : 0 < (s:ℝ) := by positivity
  have he : ∑ j, ‖m i j‖ ≤ b := by
    apply le_of_mul_le_mul_right _ hp
    rw [Finset.sum_mul]
    have ht (j : Fin 5) : ‖m i j‖ * (s:ℝ) ≤ (magnitude (A i j):ℝ) := by
      rw [Real.norm_eq_abs,← abs_of_pos hp,← abs_mul,magnitude,
        Int.cast_max,Int.cast_neg,abs_le]
      obtain ⟨hl,hu⟩ := h i j
      exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hl),
        hu.trans (le_max_right _ _)⟩
    have ha := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
    apply ha.trans
    simpa [Fin.sum_univ_succ,row,sum5] using hr i
  rw [Matrix.mulVec,dotProduct]
  refine (norm_sum_le Finset.univ (fun j => m i j * x j)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right he (norm_nonneg x))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)

theorem lower (x : V) :
    (1-1/10^12)*‖x‖ ≤ ‖real R *ᵥ (real Q *ᵥ x)‖ := by
  have h := defect.estimate (by norm_num [S]) (b:=1/10^12) (by norm_num)
    (fun i => by
      have ht : (10:ℝ)^12 * (row B i:ℝ) ≤ ((S*S:ℤ):ℝ) := by exact_mod_cast (checked i).1
      linarith only [ht]) x
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at h
  linarith only [h,norm_le_norm_sub_add x (real R *ᵥ (real Q *ᵥ x))]

theorem bijective : Function.Bijective (real Q).mulVecLin := by
  suffices h : Function.Injective (real Q).mulVecLin from
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  intro x y he
  have h := lower (x-y)
  rw [mulVec_sub,show real Q *ᵥ x = real Q *ᵥ y from he,sub_self,mulVec_zero,norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [h]))

def basis : V ≃L[ℝ] V := (LinearEquiv.ofBijective _ bijective).toContinuousLinearEquiv
def J (d : M) := (signedD d * signedD d).mulVecLin.toContinuousLinearMap
def changed (d : M) := basis.symm.toContinuousLinearMap.comp ((J d).comp basis.toContinuousLinearMap)

theorem similarity {d : M} (h : Held D T d) : ‖changed d‖ < 9601/10000 := by
  refine lt_of_le_of_lt ((changed d).opNorm_le_bound (M:=96005/100000) (by norm_num) ?_)
    (by norm_num)
  intro x
  have hw := (transformed h).estimate (by norm_num [S,T]) (b:=96004/100000) (by norm_num)
    (fun i => by
      have ht : (100000:ℝ) * (row W i:ℝ) ≤ 96004 * ((S*(T*T)*S:ℤ):ℝ) := by
        exact_mod_cast (checked i).2
      linarith only [ht]) x
  have hl := lower (changed d x)
  have he : real Q *ᵥ (changed d x) = (signedD d * signedD d) *ᵥ (real Q *ᵥ x) :=
    basis.apply_symm_apply (J d (basis x))
  rw [he,mulVec_mulVec,mulVec_mulVec] at hl
  linarith only [hw,hl,norm_nonneg x]

theorem attracts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {j : E →L[ℝ] E}
    (hf : f x = x) (hd : HasFDerivAt f j x) (hj : ‖j‖ < 1) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  let q := (1+‖j‖)/2
  have hq : q < 1 := by unfold q; linarith
  have hp : 0 ≤ q := by unfold q; positivity
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound
    (show 0 < q-‖j‖ by unfold q; linarith))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,fun y hy => ?_⟩
  have ht (n : ℕ) : dist (f^[n] y) x ≤ q^n*dist y x ∧ dist (f^[n] y) x < r := by
    induction n with
    | zero => exact ⟨by simp,hy⟩
    | succ n ih =>
      have he := hb ih.2
      rw [hf] at he
      have hn : dist (f (f^[n] y)) x ≤ q * dist (f^[n] y) x := by
        rw [dist_eq_norm,dist_eq_norm]
        linarith only [he,j.le_opNorm (f^[n] y-x),
          norm_le_norm_sub_add (f (f^[n] y)-x) (j (f^[n] y-x))]
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact ⟨hn.trans (mul_le_mul_of_nonneg_left ih.1 hp),
        hn.trans_lt ((mul_le_of_le_one_left dist_nonneg hq.le).trans_lt ih.2)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const (dist y x)
  rw [zero_mul] at ht'
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (ht n).1) ht'

def reflectLin : V →ₗ[ℝ] V where
  toFun x i := if i.val < 3 then x i else -x i
  map_add' x y := by funext i; simp; split <;> ring
  map_smul' c x := by funext i; simp

def reflect := reflectLin.toContinuousLinearMap

theorem involution (x : V) : reflect (reflect x) = x := by
  funext i
  change (if i.val < 3 then (if i.val < 3 then x i else -x i)
    else -(if i.val < 3 then x i else -x i)) = x i
  split <;> simp

def derivative (d : M) := d.mulVecLin.toContinuousLinearMap

theorem twice {f : V → V} {x : V} {d : M} (h : f x = reflect x)
    (hc : ∀ᶠ y in 𝓝 x, f (reflect (f y)) = reflect (f (f y)))
    (hD : HasFDerivAt f (derivative d) x) :
    (f ∘ f) x = x ∧ HasFDerivAt (f ∘ f) (J d) x := by
  have hf : (reflect ∘ f) x = x := by rw [Function.comp_apply,h,involution]
  have ha : HasFDerivAt (reflect ∘ f) (reflect.comp (derivative d)) x :=
    reflect.hasFDerivAt.comp x hD
  have hb : HasFDerivAt (reflect ∘ f) (reflect.comp (derivative d)) ((reflect ∘ f) x) :=
    by rw [hf]; exact ha
  have he : (f ∘ f) =ᶠ[𝓝 x] ((reflect ∘ f) ∘ (reflect ∘ f)) := by
    filter_upwards [hc] with y hy
    simp only [Function.comp_apply,hy,involution]
  have hm (y : V) : (reflect.comp (derivative d)) y = signedD d *ᵥ y := by
    funext i
    change (if i.val < 3 then (d *ᵥ y) i else -(d *ᵥ y) i) = _
    by_cases hi : i.val < 3
    · simp [mulVec,dotProduct,signedD,hi]
    · simp [mulVec,dotProduct,signedD,hi,Finset.sum_neg_distrib]
  have hp : (reflect.comp (derivative d)).comp (reflect.comp (derivative d)) = J d := by
    ext y i
    rw [ContinuousLinearMap.comp_apply,hm,hm,mulVec_mulVec]
    rfl
  refine ⟨by rw [he.eq_of_nhds,Function.comp_apply,hf,hf],?_⟩
  rw [← hp]
  exact (hb.comp x ha).congr_of_eventuallyEq he

theorem local_attraction {f : V → V} {x : V} {d : M} (h : f x = reflect x)
    (hc : ∀ᶠ y in 𝓝 x, f (reflect (f y)) = reflect (f (f y)))
    (hD : HasFDerivAt f (derivative d) x) (hd : Held D T d) :
    ∀ᶠ y in 𝓝 x, Tendsto (fun n : ℕ => (f ∘ f)^[n] y) atTop (𝓝 x) := by
  obtain ⟨hf,hj⟩ := twice h hc hD
  let g := basis.symm ∘ (f ∘ f) ∘ basis
  have hg : g (basis.symm x) = basis.symm x := by simp only [g,Function.comp_apply,basis.apply_symm_apply]; exact congrArg basis.symm hf
  have hh : HasFDerivAt (f ∘ f) (J d) (basis (basis.symm x)) := by rw [basis.apply_symm_apply]; exact hj
  have hk : HasFDerivAt g (changed d) (basis.symm x) :=
    basis.symm.hasFDerivAt.comp _ (hh.comp _ basis.hasFDerivAt)
  have ht := attracts hg hk ((similarity hd).trans (by norm_num))
  filter_upwards [(basis.symm.continuous.tendsto x).eventually ht] with y hy
  have ha := (basis.continuous.tendsto _).comp hy
  rw [basis.apply_symm_apply] at ha
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  change basis (g^[n] (basis.symm y)) = (f ∘ f)^[n] y
  induction n with
  | zero => exact basis.apply_symm_apply _
  | succ n ih =>
    -- Unfold a single iterate of the conjugated two-step map.
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    exact basis.apply_symm_apply _

end TriOctagon.Strip
