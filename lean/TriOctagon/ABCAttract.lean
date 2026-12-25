module

public import TriOctagon.StripLimit

/-! A contraction test for the return map in a norm adapted to a chosen
direction e and a transverse hyperplane. The map need only be Fréchet
differentiable at the fixed point. No invariant splitting is assumed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology
open Strip (V)

def size (P : V →L[ℝ] ℝ) (e x : V) := |P x| + ‖x - (P x) • e‖

variable {P : V →L[ℝ] ℝ} {e y : V} {f : V → V} {L : V →L[ℝ] V} {k : ℝ}

theorem size_nonneg (P : V →L[ℝ] ℝ) (e x : V) : 0 ≤ size P e x := by
  unfold size
  positivity

theorem size_triangle (P : V →L[ℝ] ℝ) (e x y : V) :
    size P e (x+y) ≤ size P e x + size P e y := by
  have he : x + y - (P x + P y) • e = (x - P x • e) + (y - P y • e) := by
    rw [add_smul]
    abel
  rw [size,size,size,map_add,he,add_add_add_comm]
  exact add_le_add (abs_add_le _ _) (norm_add_le _ _)

theorem size_scale (P : V →L[ℝ] ℝ) (e x : V) (r : ℝ) :
    size P e (r • x) = |r| * size P e x := by
  rw [size,map_smul,smul_eq_mul,abs_mul,← smul_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,size,mul_add]

theorem size_upper (P : V →L[ℝ] ℝ) (e x : V) :
    size P e x ≤ (1+‖P‖+‖P‖*‖e‖) * ‖x‖ := by
  have hp := P.le_opNorm x
  rw [Real.norm_eq_abs] at hp
  have hn := norm_sub_le x (P x • e)
  rw [norm_smul,Real.norm_eq_abs] at hn
  unfold size
  linarith only [hn,hp,mul_le_mul_of_nonneg_right hp (norm_nonneg e)]

theorem norm_upper (P : V →L[ℝ] ℝ) (e x : V) :
    ‖x‖ ≤ (1+‖e‖) * size P e x := by
  have hn := norm_le_norm_sub_add x (P x • e)
  rw [norm_smul,Real.norm_eq_abs] at hn
  unfold size
  linarith only [hn,abs_nonneg (P x),mul_nonneg (norm_nonneg e) (norm_nonneg (x-P x • e))]

theorem size_linear (he : P e = 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) (x : V) :
    size P e (L x) ≤ max (size P e (L e)) k * size P e x := by
  let v := x - P x • e
  have hz : P v = 0 := by simp [v,he]
  have hx : L x = P x • L e + L v := by rw [← map_smul,← map_add,add_sub_cancel]
  rw [hx]
  apply (size_triangle P e _ _).trans
  rw [size_scale,show size P e x = |P x| + ‖v‖ from rfl,mul_add,mul_comm |P x|]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    ((hv v hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem size_contract (he : P e = 1) (hy : f y = y) (hd : HasFDerivAt f L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ x in 𝓝 y, size P e (f x-y) ≤ q * size P e (x-y) := by
  let b := max (size P e (L e)) k
  let C := 1+‖P‖+‖P‖*‖e‖
  let D := 1+‖e‖
  let q := (1+b)/2
  have hb : b < 1 := max_lt hl hk'
  have hb' : 0 ≤ b := le_max_of_le_right hk
  have hc : 0 < C := by unfold C; positivity
  have he' : 0 < D := by unfold D; positivity
  have hq : 0 < q-b := by unfold q; linarith
  let δ := (q-b)/(C*D)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨q,by unfold q; positivity,by unfold q; linarith,?_⟩
  filter_upwards [hd.isLittleO.bound hδ] with x hx
  rw [hy] at hx
  have hr : size P e (f x-y-L (x-y)) ≤ (q-b)*size P e (x-y) := by
    calc
      _ ≤ C * ‖f x-y-L (x-y)‖ := size_upper _ _ _
      _ ≤ C * (δ * ‖x-y‖) := mul_le_mul_of_nonneg_left hx hc.le
      _ ≤ C * (δ * (D * size P e (x-y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_upper _ _ _) hδ.le) hc.le
      _ = _ := by unfold δ; field_simp
  have ht := size_triangle P e (f x-y-L (x-y)) (L (x-y))
  rw [sub_add_cancel] at ht
  apply ht.trans
  apply (add_le_add hr (size_linear he hv (x-y))).trans
  change (q-b)*size P e (x-y) + b*size P e (x-y) ≤ _
  rw [sub_mul,sub_add_cancel]

theorem attract_rate (he : P e = 1) (hy : f y = y) (hd : HasFDerivAt f L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∃ q C : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < C ∧
      ∀ᶠ x in 𝓝 y, ∀ n : ℕ, ‖f^[n] x - y‖ ≤ q^n * (C * ‖x-y‖) := by
  obtain ⟨q,hp,hq,hs⟩ := size_contract he hy hd hl hk hk' hv
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hs
  let C := 1+‖P‖+‖P‖*‖e‖
  let D := 1+‖e‖
  have hc : 0 < C := by unfold C; positivity
  have he' : 0 < D := by unfold D; positivity
  refine ⟨q,D*C,hp,hq,by positivity,Metric.eventually_nhds_iff.mpr ?_⟩
  refine ⟨r/(D*C),by positivity,fun x hx => ?_⟩
  rw [dist_eq_norm,lt_div_iff₀ (show 0 < D*C by positivity),mul_comm] at hx
  have ht (n : ℕ) : size P e (f^[n] x-y) ≤ q^n * size P e (x-y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : dist (f^[n] x) y < r := by
        rw [dist_eq_norm]
        have hu := ih.trans (mul_le_of_le_one_left (size_nonneg _ _ _)
          (pow_le_one₀ hp hq.le))
        rw [mul_assoc] at hx
        exact (norm_upper P e _).trans_lt ((mul_le_mul_of_nonneg_left
          (hu.trans (size_upper P e _)) he'.le).trans_lt hx)
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hb hn).trans (mul_le_mul_of_nonneg_left ih hp)
  intro n
  calc
    _ ≤ D * size P e (f^[n] x-y) := norm_upper P e _
    _ ≤ D * (q^n * (C * ‖x-y‖)) := mul_le_mul_of_nonneg_left
        ((ht n).trans (mul_le_mul_of_nonneg_left (size_upper _ _ _) (pow_nonneg hp n))) he'.le
    _ = _ := by ring

theorem attract_sum (he : P e = 1) (hy : f y = y) (hd : HasFDerivAt f L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∀ᶠ x in 𝓝 y, Summable (fun n : ℕ => ‖f^[n] x - y‖) := by
  obtain ⟨q,C,hp,hq,_,hs⟩ := attract_rate he hy hd hl hk hk' hv
  filter_upwards [hs] with x hx
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx
    ((summable_geometric_of_lt_one hp hq).mul_right (C*‖x-y‖))

theorem attract (he : P e = 1) (hy : f y = y) (hd : HasFDerivAt f L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∀ᶠ x in 𝓝 y, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 y) := by
  filter_upwards [attract_sum he hy hd hl hk hk' hv] with x hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero

theorem attract_stay (he : P e = 1) (hy : f y = y) (hd : HasFDerivAt f L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖)
    {s : Set V} (hs : s ∈ 𝓝 y) : ∀ᶠ x in 𝓝 y, ∀ n : ℕ, f^[n] x ∈ s := by
  obtain ⟨q,C,hp,hq,hc,hb⟩ := attract_rate he hy hd hl hk hk' hv
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [hb,Metric.ball_mem_nhds y (div_pos hr hc)] with x hx ht n
  apply hu
  rw [Metric.mem_ball,dist_eq_norm]
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hc,mul_comm] at ht
  exact (hx n).trans_lt ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp hq.le)).trans_lt ht)

end TriOctagon.ABC
