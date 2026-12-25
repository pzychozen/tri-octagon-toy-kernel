module

public import TriOctagon.AngularSystem

/-! Triangular decay with arbitrary vanishing forcing. This covers the
phase variation as well as the zero-phase jet, even at repeated rates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Filter Topology

theorem vanish {d : ℝ} (hd : 0 ≤ d) (hb : d < 1) {u v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) (he : ∀ n, u (n+1) = d*u n + v n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hv) ((1-d)*δ/2)
    (by have := sub_pos.mpr hb; positivity))
  have hu (n : ℕ) : |u (N+n)| ≤ d^n * |u N| + δ/2 := by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      have hh := hN (N+n) (Nat.le_add_right _ _)
      rw [Real.dist_eq,sub_zero] at hh
      rw [← Nat.add_assoc,he,pow_succ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hd]
      linarith only [hh,mul_le_mul_of_nonneg_left ih hd]
  have hx : Tendsto (fun n : ℕ => d^n * |u N|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hb).mul_const |u N|
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hx.eventually (gt_mem_nhds (half_pos hδ)))
  filter_upwards [eventually_ge_atTop (N+M)] with k hk
  rw [Real.dist_eq,sub_zero]
  have hz := hu (k-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ k)] at hz
  exact hz.trans_lt (by linarith [hM (k-N) (by omega)])

theorem decay {a ε : ℝ} (h : Range a ε) {u v : ℕ → Z}
    (hv : Tendsto v atTop (𝓝 0)) (he : ∀ n, u (n+1) = T a ε (u n) + v n) :
    Tendsto u atTop (𝓝 0) := by
  have ha := h.r0.trans h.ra
  have hr := h.r0
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range_bounds h
  have hA : Tendsto (fun n => (u n).1) atTop (𝓝 0) :=
    vanish (by positivity) h₁ hv.fst_nhds (fun n => by rw [he]; rfl)
  have hB : Tendsto (fun n => (u n).2.1) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => -(a^2*ε/6)*(u n).1 + (v n).2.1) atTop (𝓝 0) := by
      simpa using (hA.const_mul (-(a^2*ε/6))).add hv.snd_nhds.fst_nhds
    apply vanish (by positivity) h₂ hp
    intro n
    rw [he]
    simp only [T,Prod.fst_add,Prod.snd_add]
    ring
  have hC : Tendsto (fun n => (u n).2.2.1) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => -2*(a-2*ε)*ε*(u n).2.1 + ε^2*(u n).1/6 +
        (v n).2.2.1) atTop (𝓝 0) := by
      simpa using ((hB.const_mul (-2*(a-2*ε)*ε)).add
        ((hA.const_mul (ε^2)).div_const 6)).add hv.snd_nhds.snd_nhds.fst_nhds
    apply vanish (by positivity) h₃ hp
    intro n
    rw [he]
    simp only [T,Prod.fst_add,Prod.snd_add]
    ring
  have hD : Tendsto (fun n => (u n).2.2.2) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => -ε*((u n).2.2.1 + (1+2*a)*(u n).2.1/3 +
        a*(u n).1/18) + (v n).2.2.2) atTop (𝓝 0) := by
      simpa using (((hC.add ((hB.const_mul (1+2*a)).div_const 3)).add
        ((hA.const_mul a).div_const 18)).const_mul (-ε)).add hv.snd_nhds.snd_nhds.snd_nhds
    apply vanish hr.le h₄ hp
    intro n
    rw [he]
    simp only [T,Prod.snd_add]
    ring
  exact hA.prodMk_nhds (hB.prodMk_nhds (hC.prodMk_nhds hD))

theorem z_decay {a ε : ℝ} (h : Range a ε) : Tendsto (z a ε) atTop (𝓝 0) := by
  apply decay h (v := fun _ => 0) tendsto_const_nhds
  intro n
  rw [system,add_zero]

theorem variation_decay {a ε : ℝ} (h : Range a ε) {u : ℕ → Z}
    (he : ∀ n, u (n+1) = T a ε (u n) + Ps (T a ε (z a ε n))) :
    Tendsto u atTop (𝓝 0) := by
  apply decay h _ he
  have hc : Continuous (fun v => Ps (T a ε v)) := by unfold Ps T; fun_prop
  have hp : Ps (T a ε 0) = 0 := by ext <;> simp [Ps,T]
  simpa only [hp,Function.comp_def] using (hc.tendsto 0).comp (z_decay h)

end TriOctagon.Angular
