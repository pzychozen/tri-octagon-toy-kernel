module

public import TriOctagon.Spectrum

/-! NRG, homogeneous derivative blocks. Norm contraction on the normal space
of the complexified blocks, using all modes of the finite ring. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Contraction
open Native Spectrum
open scoped ComplexConjugate Real
variable {n : ℕ} [NeZero n]

def energy (x : State n) := ∑ i, ‖x i‖ ^ 2

theorem conjugate (j i : ZMod n) : conj (mode j i) = mode j (-i) := by
  rw [mode,mode,mul_neg,AddChar.map_neg_eq_inv,mode_phase,← Complex.exp_conj,
    ← Complex.exp_neg]
  simp

theorem parseval (x : State n) :
    energy x = n * ∑ j, ‖coefficient x j‖ ^ 2 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have inner (j : ZMod n) : ∑ i, mode j i * conj (x i) = n * conj (coefficient x j) := by
    simp only [coefficient,map_mul,map_sum,map_inv₀,map_natCast,conjugate,neg_neg,
      mul_inv_cancel_left₀ hn]
  apply Complex.ofReal_injective
  unfold energy
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  calc
    _ = ∑ i, ∑ j, (mode j i * conj (x i)) * coefficient x j := by
      apply Finset.sum_congr rfl
      intro i _
      conv => lhs; left; rw [← reconstruction x i]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,inner]
      ring

def block (a g : ℝ) (x : State n) : State n := fun i => a*x i + g*lap x i

theorem transform (a g : ℝ) (x : State n) (j : ZMod n) :
    coefficient (block a g x) j = ((a + g*eigen j : ℝ) : ℂ) * coefficient x j := by
  have shift (d : ZMod n) :
      ∑ i, mode j (-i)*x (i+d) = mode j d * ∑ i, mode j (-i)*x i := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d)
      (fun i => mode j d * (mode j (-i) * x i)))
    apply Finset.sum_congr rfl
    intro i _
    change _ = mode j d * (mode j (-(i+d)) * x (i+d))
    rw [← mul_assoc,← mode_shift,neg_add_rev,add_neg_cancel_left]
  have combine (i : ZMod n) : mode j (-i) * block a g x i =
      a*(mode j (-i)*x i) + g*((mode j (-i)*x (i+(-1)) + mode j (-i)*x (i+1)) -
        2*(mode j (-i)*x i)) := by
    simp only [block,lap,sub_eq_add_neg]
    ring
  have he := lap_mode j 0
  simp only [lap,mode_origin,zero_sub,zero_add,mul_one] at he
  simp only [coefficient,combine,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,shift]
  push_cast
  rw [← he]
  ring

def amp (eps k g : ℝ) (x : State n) := block (1-2*eps*k) g x
def phase (g l : ℝ) (x : State n) := graph (3*l) (graph g x)
def freq (j : ZMod n) : ℝ := 4 * Real.sin (π*j.val/n)^2

theorem amplitude_modes (eps k g : ℝ) (x : State n) (j : ZMod n) :
    coefficient (amp eps k g x) j =
    ((1-2*eps*k-g*freq j : ℝ) : ℂ) * coefficient x j := by
  rw [amp,transform,sine_dispersion,freq]
  push_cast
  ring

theorem phase_modes (g l : ℝ) (x : State n) (j : ZMod n) :
    coefficient (phase g l x) j =
    (((1-g*freq j)*(1-3*l*freq j) : ℝ) : ℂ) * coefficient x j := by
  have gb (p : ℝ) (v : State n) : graph p v = block 1 p v := by
    funext i
    simp [block,graph]
  rw [phase,gb,gb,transform,transform,sine_dispersion,freq]
  push_cast
  ring

def Contracts (T : State n → State n) (p : ZMod n → Prop) : Prop :=
  ∀ x, (∀ j, ¬p j → coefficient x j = 0) → x ≠ 0 → energy (T x) < energy x

theorem contraction (T : State n → State n) (p : ZMod n → Prop) (m : ZMod n → ℝ)
    (h : ∀ x j, coefficient (T x) j = (m j : ℂ)*coefficient x j) :
    Contracts T p ↔ ∀ j, p j → |m j| < 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro hc j hj
    have ht := hc (mode j) (fun k hk => by
      rw [coefficient_mode,ite_eq_right (show k ≠ j by rintro rfl; contradiction)])
      (fun he => by simpa [he] using mode_origin j)
    rw [parseval,parseval,mul_lt_mul_iff_right₀ hn] at ht
    simp [h,coefficient_mode,apply_ite (fun z : ℂ => ‖z‖),ite_pow] at ht
    nlinarith [abs_nonneg (m j), sq_abs (m j)]
  · intro hm x hp hx
    rw [parseval,parseval,mul_lt_mul_iff_right₀ hn]
    have ne : ∃ j, coefficient x j ≠ 0 := by
      by_contra! hz
      apply hx
      funext i
      simpa [hz] using (reconstruction x i).symm
    have strict (j) (hj : coefficient x j ≠ 0) :
        ‖coefficient (T x) j‖^2 < ‖coefficient x j‖^2 := by
      rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
      have hl := hm j (by by_contra hn'; exact hj (hp j hn'))
      have hm' : |m j|^2 < 1 := by nlinarith [abs_nonneg (m j)]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hm' (show 0 < ‖coefficient x j‖^2 by positivity)
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : coefficient x j = 0
      · simp [h,hj]
      · exact (strict j hj).le
    · obtain ⟨j,hj⟩ := ne
      exact ⟨j,Finset.mem_univ _,strict j hj⟩

theorem normal_test (eps k g l : ℝ) :
    (Contracts (n := n) (amp eps k g) (fun _ => True) ∧
      Contracts (n := n) (phase g l) (fun j => j ≠ 0)) ↔
    (∀ j : ZMod n, |1-2*eps*k-g*freq j| < 1) ∧
    (∀ j : ZMod n, j ≠ 0 → |(1-g*freq j)*(1-3*l*freq j)| < 1) := by
  rw [contraction _ _ _ (amplitude_modes eps k g),contraction _ _ _ (phase_modes g l)]
  simp

end TriOctagon.Contraction
