module

public import TriOctagon.D1Kinematics

/-! The ray reflection and slice determine the shape of the state jets.
All channels continue to evolve independently in the residual. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped ComplexConjugate Real

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h : ℝ}

def W (y : Param → Unknown) (h : ℝ) (i : Site) (t : ℝ) := w (y (h,ray t)) i
def B (y : Param → Unknown) (h : ℝ) (i : Site) (t : ℝ) := stage h (ray t) (w (y (h,ray t))) i
def D (y : Param → Unknown) (h : ℝ) (i : Site) (t : ℝ) :=
  dose (stage h (ray t) (w (y (h,ray t)))) i - rate y h (ray t)
def N (y : Param → Unknown) (h t : ℝ) := rate y h (ray t)

theorem ray_smooth : ContDiff ℝ ⊤ ray := by
  apply contDiff_pi.mpr
  intro i
  unfold ray; split_ifs <;> fun_prop

theorem local_ray (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ∀ᶠ t in 𝓝 0, residual (h,ray t) (y (h,ray t)) = 0 ∧
      y (h,ray (-t)) = mirror 2 (y (h,ray t)) := by
  have hu : Tendsto ray (𝓝 0) (𝓝 0) := by simpa [ray_zero] using ray_smooth.continuous.tendsto 0
  filter_upwards [hu.eventually (Metric.ball_mem_nhds _ hf.delta)] with t ht
  have hx : ‖ray t‖ < δ := by simpa using ht
  have hv : ray (-t) = swap 2 (ray t) := (ray_swap t).symm
  exact ⟨(hf.selected h hh _ hx).2.2.1,hv ▸ branch_swap hf hh hx 2⟩

theorem curve_analytic (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ContDiffAt ℝ ⊤ (fun t => y (h,ray t)) 0 := by
  have he := (hf.selected h hh 0 (by simpa using hf.delta)).1
  have h0 : ContDiffAt ℝ ⊤ y (h,ray 0) := by rw [ray_zero]; exact he.contDiffAt
  exact h0.comp 0 (f := fun t => (h,ray t)) (contDiffAt_const.prodMk ray_smooth.contDiffAt)

theorem state_curve (hf : Family δ ρ r y) (hh : h ∈ rangeH) (i : Site) :
    ∃ u v a b, C (W y h i) u v a b := by
  have hc : ContDiffAt ℝ ⊤ (W y h i) 0 := by
    have := curve_analytic hf hh
    unfold W w
    simp only [Pi.add_apply]
    exact contDiffAt_const.add (contDiffAt_pi.mp this.fst i)
  obtain ⟨u,a,_,hr⟩ := J.expand (re_contDiff.contDiffAt.comp 0 hc).analyticAt
  obtain ⟨v,b,_,hi⟩ := J.expand (im_contDiff.contDiffAt.comp 0 hc).analyticAt
  have hz : W y h i 0 = 1 := by simp [W,ray_zero,hf.ref h hh]
  simp only [Function.comp_def,hz,Complex.one_re,Complex.one_im] at hr hi
  exact ⟨u,v,a,b,_,_,hr,hi⟩

theorem shape (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ∃ u v a b f, C (W y h 0) u v a f ∧ C (W y h 1) 0 (-2*v) b 0 ∧
      C (W y h 2) (-u) v a (-f) := by
  obtain ⟨u,v,a,f,h0⟩ := state_curve hf hh 0
  obtain ⟨k,l,b,m,_,_,hr,hi⟩ := state_curve hf hh 1
  have he (i : Site) : ∀ᶠ t in 𝓝 0, W y h i (-1*t) = conj (W y h (2-i) t) := by
    filter_upwards [local_ray hf hh] with t ht
    simp only [W,neg_one_mul,ht.2,w_mirror,reverse]
  have hk := (hr.pre (-1)).coeff hr (by
    filter_upwards [he 1] with t ht; rw [ht,Complex.conj_re,show (2:Site)-1=1 by decide])
  have hm := (hi.pre (-1)).coeff (hi.scale (-1)) (by
    filter_upwards [he 1] with t ht; rw [ht,Complex.conj_im,show (2:Site)-1=1 by decide,neg_one_mul])
  have h2 : C (W y h 2) (-u) v a (-f) := by
    obtain ⟨_,_,hu,hv⟩ := h0
    refine ⟨_,_,((hu.pre (-1)).change rfl (by ring) (by ring) rfl).congr ?_,
      (((hv.pre (-1)).scale (-1)).change (by ring) (by ring) (by ring) rfl).congr ?_⟩
    · filter_upwards [he 0] with t ht; rw [ht,sub_zero,Complex.conj_re]
    · filter_upwards [he 0] with t ht; rw [ht,sub_zero,Complex.conj_im]; ring
  refine ⟨u,v,a,b,f,h0,?_,h2⟩
  obtain ⟨_,_,_,hA⟩ := h0
  obtain ⟨_,_,_,hB⟩ := h2
  have hg := ((hA.add hi).add hB).coeff (J.const 0) (by
    filter_upwards [local_ray hf hh] with t ht
    have hs := congrArg Prod.snd ht.1
    simp [residual,NormalForms.sum3] at hs
    simp [W,w]; linarith)
  exact ⟨_,_,hr.change rfl (by linarith only [hk.2.1]) rfl rfl,
    hi.change rfl (by linarith only [hg.2.1]) (by linarith only [hm.2.2.1]) rfl⟩

theorem rate_curve (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ∃ n, J (N y h) 0 0 0 n := by
  have ha := rate_factor hf hh
  have ht : ContDiffAt ℝ ⊤ (fun t => (h,ray t)) 0 :=
    contDiffAt_const.prodMk ray_smooth.contDiffAt
  have hu : AnalyticAt ℝ (dividedRate y) (h,ray 0) := by rw [ray_zero]; exact ha.1
  obtain ⟨_,_,_,hr⟩ := J.expand (hu.comp (f := fun t => (h,ray t)) ht.analyticAt)
  have hp := (((J.var.mul J.var).mul J.var).scale 2).mul hr
  have hc := ht.continuousAt.tendsto
  rw [ray_zero] at hc
  refine ⟨_,(hp.change (by ring) (by ring) (by ring) rfl).congr ?_⟩
  filter_upwards [hc.eventually ha.2] with t hs
  change rate y h (ray t) = A (ray t) * dividedRate y (h,ray t) at hs
  rw [N,hs,(ray_factor t).2]; simp only [Function.comp_apply]; ring

end TriOctagon.D1
