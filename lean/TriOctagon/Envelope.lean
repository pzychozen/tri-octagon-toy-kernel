module

public import TriOctagon.Lens
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Paper E §§3,19 and Atlas 06. Exact defaults, long-time limits and the
pure read operation, all downstream of the state update. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Lens

open TriOctagon.Readouts Filter Topology
open scoped Real

theorem default_miss (a : ℝ) (ha : a ≠ 0) (n : ℤ) :
    |sample a (61/250) n| < |a| := by
  have hm : ¬ (∃ q : ℤ, sample a (61/250) q ^ 2 = a ^ 2) := by
    rw [exact_hit ha]
    rintro ⟨k,hk⟩
    have hp : (0:ℝ) < k := pos_of_mul_pos_right (by linarith : 0 < π * (k:ℝ)) Real.pi_pos.le
    have hk' : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast hp
      omega
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
    nlinarith [Real.two_le_pi]
  have hle : |sample a (61/250) n| ≤ |a| := by
    unfold sample harmonic
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _)
  refine lt_of_le_of_ne hle (fun h => hm ⟨n,?_⟩)
  rw [← sq_abs, h, sq_abs]

theorem attained (a lock : ℝ) :
    harmonic a lock lock = a ∧ harmonic a lock (lock+π/3) = -a := by
  rw [(harmonic_shift a lock lock).1]
  simp [harmonic]

theorem staged_limit (z : ℕ → Triad) (θ t : ℕ → ℝ) (scale lock γ : ℝ)
    (hg : 0 < γ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => staged (z n) scale lock (θ n) γ (t n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-γ*t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_iff_neg ht).mpr (by linarith))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => |scale| * Real.exp (-γ*t n)) atTop (𝓝 0) by
      simpa using he.const_mul |scale|) (fun n => norm_nonneg _) ?_
  intro n
  simp only [sub_zero,Real.norm_eq_abs,staged,harmonic,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  rw [abs_of_nonneg (saturation (z n)).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (saturation _).2.le

theorem constant_limit (b m : ℝ) :
    Tendsto (ema (fun _ => b) m) atTop (𝓝 b) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)
  have he : ema (fun _ => b) m = fun n => (99/100)^n * (m-b) + b := by
    funext n
    exact sub_eq_iff_eq_add.mp (ema_decay b m n)
  rw [he]
  simpa using (h.mul_const (m-b)).add_const b

/-- A fixed input and angle have a genuine long-time limit under H. -/
theorem committed_limit (z : Triad) (scale lock θ m : ℝ) :
    Tendsto (fun n => committed z scale lock θ (memory (fun _ => z) m n)) atTop
      (𝓝 (harmonic (scale * rho z) lock θ + innovation z)) := by
  simp only [memory_eq_ema, committed]
  exact (constant_limit (innovation z) m).const_add _

theorem persistent_example (m : ℝ) :
    let z : Triad := fun _ => Complex.I
    Tendsto (fun n => committed z 1 0 (π/6) (memory (fun _ => z) m n)) atTop (𝓝 (1/2)) := by
  intro z
  have h := committed_limit z 1 0 (π/6) m
  have hi : innovation z = 1/2 := by
    norm_num [z,innovation,cubic,Complex.mul_im,Complex.mul_re]
  simpa [hi,harmonic,show 3*(π/6) = π/2 by ring] using h

/-- State-passing semantics of the H scalar read in z_manifold.observe_ema. -/
def readH (z : Triad) (scale lock θ m : ℝ) : ℝ × ℝ := (committed z scale lock θ m,m)

theorem pure_read (z : Triad) (scale lock θ m : ℝ) :
    readH z scale lock θ m = (harmonic (scale * rho z) lock θ + m,m) ∧
    (fun x => (readH z scale lock θ x).2)^[1] m = m := by
  exact ⟨rfl,rfl⟩

theorem no_read_advance (z : ℕ → Triad) (θ : ℕ → ℝ) (scale lock m : ℝ) (n : ℕ) :
    Nat.rec m (fun i a => (readH (z i) scale lock (θ i) a).2) n = m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

end TriOctagon.Lens
