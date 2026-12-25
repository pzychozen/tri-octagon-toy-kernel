module

public import TriOctagon.PhaseScaleTaylor

/-! Joint remainder estimate of Paper F (61), from the full native family on a common disk. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric Asymptotics

variable {r : ℝ} {L : ℂ → C(↥(closedBall (0:ℂ) r),ℂ)}

namespace Family
variable (H : Family g ε φ r L)
include H

theorem symmetric {t z : ℝ} (ht : |t| < r) (hz : |z| < r) :
    read (L z) (-(t:ℂ)) = read (L z) t := by
  by_cases e : t = 0
  · simp [e]
  rw [← Complex.ofReal_neg]
  refine tendsto_nhds_unique (H.physical _ z (neg_ne_zero.mpr e) (by rwa [abs_neg]) hz)
    ((H.physical _ z e ht hz).congr' ?_)
  exact Eventually.of_forall fun n => by simp only [parity]

theorem lower {z : ℝ} (hz : |z| < r) (k : ℕ) (hk : k ≤ 3) :
    drop (read (L z)) k 0 = 0 := by
  obtain ⟨T,h,hL⟩ := H.witness
  have h0 := H.positive
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self h0,ball_subset_closedBall⟩
  have hz' : (z:ℂ) ∈ ball (0:ℂ) r := by simpa [mem_ball] using hz
  have hb : (1-3*g)*(1-9*z) ≠ 0 := by
    have ha := (T.valid _ (T.stays (h _ hz' 0 (mem_closedBall_self h0.le)) 0)).2.2.1
    change (1-3*(g:ℂ))*(1-9*(z:ℂ)) ≠ 0 at ha
    exact_mod_cast ha
  let F (n : ℕ) := sectionMap (closedBall 0 r) (value g ε φ n) z
  have hF (n : ℕ) : DifferentiableOn ℂ (read (F n)) (ball 0 r) := h.seed w n _ hz'
  have hd (n : ℕ) : drop (read (F n)) k 0 = 0 := by
    apply ratio_analytic ((hF n).analyticAt (ball_mem_nhds _ h0))
    have ht := lower_limit hb ε φ n k hk
    have hm : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    have hv := (Complex.continuous_ofReal.tendsto _).comp ht
    rw [Complex.ofReal_zero] at hv
    apply hv.congr'
    filter_upwards [hm.eventually (closedBall_mem_nhds _ h0),self_mem_nhdsWithin] with t he hn
    simp only [F,Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow,h.read_real n he hz' hn]
  have he := (w.transfer (F:=F) (hL.tendsto_at hz') (Eventually.of_forall hF) k).1.tendsto_at w.zero
  rw [drop_coefficient ((H.seed _ hz').analyticAt (ball_mem_nhds _ h0))]
  exact tendsto_nhds_unique (he.div_const _) (tendsto_const_nhds.congr' (Eventually.of_forall
    fun n => by dsimp only; rw [← drop_coefficient ((hF n).analyticAt (ball_mem_nhds _ h0)),hd]))

theorem bounded {z : ℂ} (hz : z ∈ ball 0 r) :
    ∀ x ∈ ball (0:ℂ) r, ‖read (L z) x‖ ≤ 1 := by
  obtain ⟨T,h,hL⟩ := H.witness
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self H.positive,ball_subset_closedBall⟩
  intro x hx
  apply le_of_tendsto ((w.uniform (hL.tendsto_at hz)).tendsto_at hx).norm
  refine Eventually.of_forall fun n => ?_
  simp only [read_apply _ (w.sub hx),restriction (h.regular n _ hz)]
  exact (T.valid _ (T.stays (h _ hz x (w.sub hx)) n)).2.2.2.2.2.le

theorem sixth {t z : ℝ} (ht : |t| < r) (hz : |z| < r) :
    ‖read (L z) t - (t:ℂ)^4 * fourth (L z)‖ ≤ |t|^6*(2/r)^6 := by
  have hr := H.positive
  have hu : (z:ℂ) ∈ ball 0 r := by simpa [mem_ball] using hz
  have he := symmetric_bound hr (H.seed _ hu) (H.bounded hu) (H.lower hz)
    (show (t:ℂ) ∈ ball (0:ℂ) r by simpa [mem_ball] using ht) (H.symmetric ht hz)
  rw [drop_coefficient ((H.seed _ hu).analyticAt (ball_mem_nhds _ hr))] at he
  norm_num [PhaseResponse.fourth,Nat.factorial] at he ⊢
  exact he

theorem quadratic {z : ℂ} (hz : z ∈ ball 0 r) :
    ‖fourth (L z) - (constantTerm (1-3*g) ε + z * Angular.slope (1-3*g) ε : ℂ) *
      Real.sin (6*φ)‖ ≤ ‖z‖^2*(2/r)^6 := by
  have hr := H.positive
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self hr,ball_subset_closedBall⟩
  let f z := fourth (L z)
  have hd : DifferentiableOn ℂ f (ball 0 r) := fun x hx =>
    (w.differentiate (H.parameter.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
      ((isOpen_ball.eventually_mem hx).mono H.seed)).1.differentiableAt.differentiableWithinAt
  have hb : ∀ x ∈ ball (0:ℂ) r, ‖f x‖ ≤ (2/r)^4 := by
    intro x hx
    have he := (drop_bound hr (H.seed x hx) (H.bounded hx) 4).2 0 w.zero
    rw [drop_coefficient ((H.seed _ hx).analyticAt (ball_mem_nhds _ hr))] at he
    norm_num [f,PhaseResponse.fourth,Nat.factorial] at he ⊢
    exact he
  have ht := (drop_bound hr hd hb 2).2 z hz
  have h (n : ℕ) : drop f n z = drop f n 0 + z * drop f (n+1) z := by
    rw [next_drop,ds_identity]; ring
  have e : f z = f 0 + z*deriv f 0 + z^2*drop f 2 z := by
    have h1 : drop f 1 0 = deriv f 0 := by rw [next_drop,dslope_same]; rfl
    rw [show f z = drop f 0 z from rfl,h 0,h 1,h1,show drop f 0 0 = f 0 from rfl]
    ring
  obtain ⟨h0,h1,_⟩ := H.coefficients
  have eq : fourth (L z) - (constantTerm (1-3*g) ε + z * Angular.slope (1-3*g) ε : ℂ) *
      Real.sin (6*φ) = z^2*drop f 2 z := by
    rw [← show f z = fourth (L z) from rfl,e,show f 0 = _ from h0,show deriv f 0 = _ from h1.deriv]
    push_cast
    ring
  rw [eq,norm_mul,norm_pow]
  rw [← pow_add] at ht
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Family

theorem joint_expansion (hr : Range (1-3*g) ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : ℝ, ∃ L : ℂ → C(↥(closedBall (0:ℂ) r),ℂ), Family g ε φ r L ∧
      (∀ z ∈ ball (0:ℂ) r, ‖fourth (L z) - (constantTerm (1-3*g) ε +
        z * Angular.slope (1-3*g) ε : ℂ) * Real.sin (6*φ)‖ ≤ ‖z‖^2*(2/r)^6) ∧
      ∀ t z : ℝ, |t| < r → |z| < r →
        ‖read (L z) t - (t:ℂ)^4 * fourth (L z)‖ ≤ |t|^6*(2/r)^6 := by
  obtain ⟨r,hp,h⟩ := native_limit hr
  refine ⟨r,hp,?_⟩
  intro φ
  obtain ⟨L,hL⟩ := h φ
  exact ⟨L,hL,fun _ => hL.quadratic,fun _ _ => hL.sixth⟩

end TriOctagon.PhaseScale
