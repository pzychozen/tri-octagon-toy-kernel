module

public import TriOctagon.ABCAttract

/-! A moving tangent and a fixed transverse hyperplane. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology
open Strip (V)
variable {P : V →L[ℝ] ℝ} {v w : V} {J : V →L[ℝ] V} {b : ℝ}

theorem tangent_step (hv : P v = 1) (he : J v = v - b • w)
    (hp : 0 < b) (hs : b*P w < 1) (hw : ‖w - P w • v‖ < P w) :
    size P v (J v) < 1 := by
  have hh : v - b • w - (1-b*P w) • v = -(b • (w - P w • v)) := by
    rw [sub_smul,one_smul,smul_sub,smul_smul]
    abel
  rw [size,he,map_sub,hv,map_smul,smul_eq_mul,hh,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (sub_pos.mpr hs)]
  linarith only [mul_lt_mul_of_pos_left hw hp]

variable {e W : ℝ → V} {J₀ : V →L[ℝ] V} {A : ℝ → V →L[ℝ] V} {e₀ : V}
  {β : ℝ → ℝ} {σ : ℝ}

theorem tangent_strict (h₀ : P e₀ = 1) (hσ : 0 < σ)
    (he : Tendsto e (𝓝[>] 0) (𝓝 e₀)) (hw : Tendsto W (𝓝[>] 0) (𝓝 (σ • e₀)))
    (hb : Tendsto β (𝓝[>] 0) (𝓝 0))
    (hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < β a ∧ P (e a) = 1 ∧ A a (e a) = e a - β a • W a) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), size P (e a) (A a (e a)) < 1 := by
  have hl : Tendsto (fun a => P (W a)) (𝓝[>] 0) (𝓝 σ) := by
    simpa only [map_smul,h₀,smul_eq_mul,mul_one,Function.comp_def] using
      (P.continuous.tendsto _).comp hw
  have hr : Tendsto (fun a => ‖W a - P (W a) • e a‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hw.sub (hl.smul he)).norm
  filter_upwards [hs,(hb.mul hl).eventually (gt_mem_nhds (by simp : (0:ℝ)*σ < 1)),
    hr.eventually_lt hl hσ] with a h h₁ h₂
  exact tangent_step h.2.1 h.2.2 h.1 h₁ h₂

theorem transverse_strict
    (h₀ : ∀ v, P v = 0 → P (J₀ v) = 0 ∧ ‖J₀ v‖ ≤ (9/10:ℝ)*‖v‖)
    (he : Tendsto e (𝓝[>] 0) (𝓝 e₀)) (ha : Tendsto A (𝓝[>] 0) (𝓝 J₀)) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, P v = 0 → size P (e a) (A a v) ≤ (19/20:ℝ)*‖v‖ := by
  have ht : Tendsto (fun a => (1+‖P‖+‖P‖*‖e a‖) * ‖A a-J₀‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=1+‖P‖) |>.add (he.norm.const_mul ‖P‖)).mul
      (ha.sub_const J₀).norm
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num))] with a ha'
  intro v hv
  have hδ := (size_upper P (e a) ((A a-J₀) v)).trans (mul_le_mul_of_nonneg_left
    ((A a-J₀).le_opNorm v) (by positivity))
  rw [← mul_assoc] at hδ
  have h₁ := hδ.trans (mul_le_mul_of_nonneg_right ha'.le (norm_nonneg v))
  have h₂ : size P (e a) (J₀ v) ≤ 9/10*‖v‖ := by
    simpa [size,(h₀ v hv).1] using (h₀ v hv).2
  have h₃ := size_triangle P (e a) ((A a-J₀) v) (J₀ v)
  rw [show (A a-J₀) v = A a v - J₀ v from rfl,sub_add_cancel] at h₃
  apply h₃.trans
  convert add_le_add h₁ h₂ using 1
  ring

end TriOctagon.ABC
