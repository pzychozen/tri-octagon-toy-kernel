module

public import TriOctagon.Returning

/-! # Strict narrowing of a nontrivial ordinary sixty-degree sector -/

@[expose] public section
noncomputable section
namespace TriOctagon.Sectors
open Native Bearings Symmetry Returning
open scoped Real ComplexConjugate

def Interior (x : Tri) (a b : ℝ) := ∀ i, ∃ u ∈ Set.Ioo a b, Lifted (x i) u

private theorem mix (v : Wells 3) (h : ∀ j, 0 ≤ v j) (hp : ∃ j, 0 < v j)
    {c : ℝ} (hc : 0 < c) (i : ZMod 3) :
    0 < c*v i + (v (i-1) + v (i+1))/60 := by
  obtain ⟨j,hj⟩ := hp
  have ht : j = i ∨ j = i-1 ∨ j = i+1 := by clear hj; revert i j; decide
  have hl := mul_nonneg hc.le (h i)
  rcases ht with rfl|rfl|rfl
  · linarith [mul_pos hc hj,h (j-1),h (j+1)]
  · linarith [h (i+1)]
  · linarith [h (i-1)]

theorem strict_stage {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {a b : ℝ} (hw : b-a ≤ π/3) {θ : Wells 3} (hθ : ∀ i, θ i ∈ Set.Icc a b)
    (he : ∀ i, Lifted (x i) (θ i)) (hl : ∃ i, a < θ i) (hr : ∃ i, θ i < b) :
    Interior (stage x) a b ∧ ∀ i, stage x i ≠ 0 := by
  have low (i : ZMod 3) : 0 ≤ (frame a (x i)).im := by
    rw [frame_im (he i)]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [(hθ i).1]) (by linarith [(hθ i).2,Real.pi_pos]))
  have high (i : ZMod 3) : 0 ≤ -(frame b (x i)).im := by
    rw [frame_im (he i), ← mul_neg, ← Real.sin_neg]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [(hθ i).2]) (by linarith [(hθ i).1,Real.pi_pos]))
  obtain ⟨j,hj⟩ := hl
  obtain ⟨k,hk⟩ := hr
  have hp : 0 < (frame a (x j)).im := by
    rw [frame_im (he j)]
    exact mul_pos (norm_pos_iff.mpr (hn j)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [(hθ j).2,Real.pi_pos]))
  have hq : 0 < -(frame b (x k)).im := by
    rw [frame_im (he k), ← mul_neg, ← Real.sin_neg]
    exact mul_pos (norm_pos_iff.mpr (hn k)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [(hθ k).1,Real.pi_pos]))
  have left (i : ZMod 3) : 0 < (frame a (stage x i)).im := by
    rw [stage_im]
    exact mix (fun r => (frame a (x r)).im) low ⟨j,hp⟩ (coeff_pos (hx.trans cap_small.le) i) i
  have right (i : ZMod 3) : (frame b (stage x i)).im < 0 := by
    have h := mix (fun r => -(frame b (x r)).im) high ⟨k,hq⟩ (coeff_pos (hx.trans cap_small.le) i) i
    rw [stage_im]
    linarith only [h]
  have nz (i : ZMod 3) : stage x i ≠ 0 := by
    intro e
    have := left i
    simp [e,frame] at this
  refine ⟨?_,nz⟩
  intro i
  have ht := Complex.arg_nonneg_iff.mpr (left i).le
  have hs := frame_lift (stage x i) a
  refine ⟨_,⟨?_,?_⟩,hs⟩
  · have h := left i
    rw [frame_im hs] at h
    by_contra! hbad
    rw [show a + (frame a (stage x i)).arg - a = 0 by linarith, Real.sin_zero, mul_zero] at h
    exact lt_irrefl _ h
  · have h := right i
    rw [frame_im hs] at h
    by_contra! hbad
    exact (not_le_of_gt h) (mul_nonneg (norm_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Complex.arg_le_pi (frame a (stage x i)),(hθ j).2])))

private theorem pair_bound {a b u v : ℝ} (hw : b-a ≤ π/3)
    (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b) :
    -3*(u-a) ≤ Real.sin (3*(v-u)) ∧ Real.sin (3*(v-u)) ≤ 3*(b-u) := by
  obtain ⟨hl,hh⟩ := hu
  obtain ⟨hl',hh'⟩ := hv
  rcases le_total u v with h|h
  · exact ⟨le_trans (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith)), (Real.sin_le (by linarith)).trans (by linarith)⟩
  · rw [show 3*(v-u) = -(3*(u-v)) by ring, Real.sin_neg]
    have hp := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ 3*(u-v)) (by linarith)
    constructor <;> linarith [Real.sin_le (by linarith : 0 ≤ 3*(u-v))]

theorem interior_sync {x : Tri} {a b : ℝ} (hw : b-a ≤ π/3)
    (h : Interior (stage x) a b) (nz : ∀ i, stage x i ≠ 0) :
    Interior (phaseStep x) a b ∧ ∀ i, phaseStep x i ≠ 0 := by
  unfold Interior at h
  choose θ ht hv using h
  have hn (i : ZMod 3) : ‖phaseStep x i‖ = ‖stage x i‖ := norm_step _ _ _ _ _ _
  refine ⟨?_,fun i => norm_ne_zero_iff.mp ((hn i).trans_ne (norm_ne_zero_iff.mpr (nz i)))⟩
  intro i
  refine ⟨outputAngle θ i,?_,?_⟩
  · unfold outputAngle
    constructor <;> linarith only [pair_bound hw (ht i) (ht (i-1)), pair_bound hw (ht i) (ht (i+1)),
      (ht i).1,(ht i).2]
  · have he : outputAngle θ i = θ i + kick (1/300) (stage x) i := by
      rw [outputAngle,kick,pair_lifted (hv i) (hv (i-1)) (nz i) (nz _),
        pair_lifted (hv i) (hv (i+1)) (nz i) (nz _)]
    rw [Lifted,he,hn,rotor_add,← mul_assoc,← show stage x i = _ from hv i]
    rfl

theorem strict_block {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {a b : ℝ} (hw : b-a ≤ π/3) {θ : Wells 3} (hθ : ∀ i, θ i ∈ Set.Icc a b)
    (he : ∀ i, Lifted (x i) (θ i)) (hl : ∃ i, a < θ i) (hr : ∃ i, θ i < b)
    (n : ℕ) : Interior (phaseStep^[n+1] x) a b ∧ ∀ i, phaseStep^[n+1] x i ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨h,hz⟩ := strict_stage hx hn hw hθ he hl hr
    exact interior_sync hw h hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h,hz⟩ := ih
    unfold Interior at h
    choose φ hp hv using h
    obtain ⟨ha,hb⟩ := strict_stage (iter_bound le_rfl cap_small.le hx (n+1)) hz hw
      (fun i => Set.mem_Icc_of_Ioo (hp i)) hv ⟨0,(hp 0).1⟩ ⟨0,(hp 0).2⟩
    exact interior_sync hw ha hb

theorem aligned_return {x : Tri} (hx : ‖x‖ ≤ cap) (hn : ∀ i, x i ≠ 0)
    {a b : ℝ} (ha : Arc x a b) (hw : b-a ≤ π/3)
    {p : ℕ} (hp : 0 < p) {μ : ℂ} (hu : ‖μ‖ = 1) (he : phaseStep^[p] x = rotate μ x) :
    ∃ t, ∀ i, Lifted (x i) t := by
  unfold Arc at ha
  choose θ ht hv using ha
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ θ Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ θ Finset.univ_nonempty
  have h (k : ZMod 3) : θ k ∈ Set.Icc (θ i) (θ j) :=
    ⟨hi k (Finset.mem_univ _),hj k (Finset.mem_univ _)⟩
  rcases (h j).1.eq_or_lt with hsame|hne
  · refine ⟨θ i,fun k => ?_⟩
    rw [show θ i = θ k by linarith [(h k).1,(h k).2]]
    exact hv k
  have wd : θ j - θ i ≤ π/3 := by linarith [(ht i).1,(ht j).2]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hstrict := (strict_block hx hn wd h hv ⟨j,hne⟩ ⟨i,hne⟩ n).1
  rw [he] at hstrict
  obtain ⟨u,⟨ul,uh⟩,hu'⟩ := hstrict i
  obtain ⟨v,⟨vl,vh⟩,hv'⟩ := hstrict j
  have hd : |v-u| < θ j - θ i := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hd
  rw [Real.cos_abs] at hcos
  have eq : conj (rotate μ x i) * rotate μ x j = conj (x i)*x j := by
    simp only [rotate,map_mul]
    calc
      _ = (μ*conj μ)*(conj (x i)*x j) := by ring
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hm (k : ZMod 3) : ‖rotate μ x k‖ = ‖x k‖ := by simp [rotate,hu]
  rw [lifted_product hu' hv',lifted_product (hv i) (hv j),hm,hm] at eq
  have hp' : (‖x i‖*‖x j‖:ℝ) ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.mpr (hn _)) (norm_ne_zero_iff.mpr (hn _))
  have heq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp') eq
  have heq' := congrArg Complex.re heq
  rw [(rotor_coord _).1,(rotor_coord _).1] at heq'
  exact (hcos.ne heq'.symm).elim

end TriOctagon.Sectors
