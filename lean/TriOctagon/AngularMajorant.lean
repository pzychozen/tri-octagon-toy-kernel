module

public import TriOctagon.AngularExchange

/-! Paper F Appendix D. A uniform parameter set and radius are inputs.
The maps here are the post-normalization maps, not the original triad step. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Filter Topology

variable {E P : Type*} [NormedAddCommGroup E]

structure Chart (G D B : E → E) (η q M r : ℝ) (d : ℕ) : Prop where
  ηpos : 0 < η
  qpos : 0 ≤ q
  qsmall : q ≤ 1
  mpos : 0 ≤ M
  decay : q^d < η
  left : ∀ z, B (D z) = z
  inv : ∀ z w, ‖B z - B w‖ ≤ η⁻¹*‖z-w‖
  shrink : ∀ z, ‖z‖ ≤ r → ‖G z‖ ≤ q*‖z‖
  remainder : ∀ z, ‖z‖ ≤ r → ‖G z - D z‖ ≤ M*‖z‖^d

def chartStep (G B : E → E) (n : ℕ) (z : E) := B^[n] (G^[n] z)

variable {G D B : E → E} {η q M r : ℝ} {d : ℕ}

theorem chart_decay (h : Chart G D B η q M r d) {z : E} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖G^[n] z‖ ≤ q^n * ‖z‖ ∧ ‖G^[n] z‖ ≤ r := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨(h.shrink _ ih.2).trans (mul_le_mul_of_nonneg_left ih.1 h.qpos),
      (h.shrink _ ih.2).trans ((mul_le_of_le_one_left (norm_nonneg _) h.qsmall).trans ih.2)⟩

theorem inverse_lip (h : Chart G D B η q M r d) (n : ℕ) (z w : E) :
    ‖B^[n] z - B^[n] w‖ ≤ η⁻¹^n * ‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.inv _ _).trans (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr h.ηpos.le))

theorem majorant (h : Chart G D B η q M r d) {z : E} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖chartStep G B (n+1) z - chartStep G B n z‖ ≤ M/η * (q^d/η)^n * ‖z‖^d := by
  have hg := chart_decay h hz n
  have hp := inverse_lip h (n+1) (G (G^[n] z)) (D (G^[n] z))
  rw [Function.iterate_succ_apply B n (D _),h.left] at hp
  rw [chartStep,chartStep,Function.iterate_succ_apply' G]
  refine hp.trans ?_
  calc
    _ ≤ η⁻¹^(n+1) * (M*(q^n * ‖z‖)^d) := mul_le_mul_of_nonneg_left
      ((h.remainder _ hg.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hg.1 d) h.mpos)) (pow_nonneg (inv_nonneg.mpr h.ηpos.le) _)
    _ = _ := by
      rw [mul_pow,← pow_mul,mul_comm n d,pow_mul,div_eq_mul_inv,div_eq_mul_inv,mul_pow,pow_succ]
      ring

theorem uniform_chart [CompleteSpace E] {A : Set P} {g b diag : P → E → E}
    (ha : A.Nonempty) (h : ∀ p ∈ A, Chart (g p) (diag p) (b p) η q M r d) :
    ∃ f : P × E → E, TendstoUniformlyOn
      (fun n x => chartStep (g x.1) (b x.1) n x.2) f atTop
      {x : P × E | x.1 ∈ A ∧ ‖x.2‖ ≤ r} := by
  obtain ⟨p,hp⟩ := ha
  have ht := h p hp
  have he := ht.ηpos
  have hq := ht.qpos
  have hm := ht.mpos
  let H (n : ℕ) (x : P × E) := chartStep (g x.1) (b x.1) n x.2
  let f (n : ℕ) (x : P × E) := H (n+1) x - H n x
  have hu : Summable (fun n : ℕ => (M/η * r^d) * (q^d/η)^n) :=
    (summable_geometric_of_lt_one (by positivity : 0 ≤ q^d/η)
      ((div_lt_one he).mpr ht.decay)).mul_left _
  have hh := tendstoUniformlyOn_tsum_nat (f := f) (s := {x : P × E | x.1 ∈ A ∧ ‖x.2‖ ≤ r})
    hu (by
      rintro n x ⟨h₁,h₂⟩
      refine (majorant (h _ h₁) h₂ n).trans ?_
      rw [mul_right_comm (M/η) (r^d)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ d) (by positivity))
  refine ⟨fun x => (∑' n, f n x) + H 0 x,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh ε hε] with n hn
  intro x hx
  have hs : ∑ i ∈ Finset.range n, f i x = H n x - H 0 x :=
    Finset.sum_range_sub (fun i => H i x) n
  have hh' := hn x hx
  rw [hs,dist_eq_norm,sub_sub_eq_add_sub] at hh'
  exact (dist_eq_norm _ _).trans_lt hh'

theorem paper_majorant : (19/20:ℝ)^28 < 1/4 := by norm_num

end TriOctagon.Angular
