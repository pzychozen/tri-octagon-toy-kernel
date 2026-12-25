module

public import TriOctagon.D1Wave

/-! Opposite kick jets follow from antisymmetry of the actual kick.
The two independent scalar equations come from the prestage angles. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h u v a b f l m n : ℝ}

theorem kick_total (p : Tri) : dose p 0 + dose p 1 + dose p 2 = 0 := by
  have he (a b : ℂ) : triple a b = - triple b a := by
    have ha : sine a b = - sine b a := by unfold sine; rw [mul_comm ‖a‖,← neg_div]; ring_nf
    rw [triple,ha,triple]; ring
  change (triple (p 0) (p 2) + triple (p 0) (p 1))/30 +
    (triple (p 1) (p 0) + triple (p 1) (p 2))/30 +
    (triple (p 2) (p 1) + triple (p 2) (p 0))/30 = _
  rw [he (p 0) (p 2),he (p 0) (p 1),he (p 1) (p 2)]
  ring

theorem forcing_sum (y : Param → Unknown) (h t : ℝ) :
    D y h 0 t + D y h 1 t + D y h 2 t = -3*N y h t := by
  unfold D N
  linear_combination kick_total (stage h (ray t) (w (y (h,ray t))))

theorem analytic_input (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ContDiffAt ℝ ⊤ (fun t => ((h,ray t),y (h,ray t))) 0 :=
  (contDiffAt_const.prodMk ray_smooth.contDiffAt).prodMk (curve_analytic hf hh)

theorem world (hf : Family δ ρ r y) (hh : h ∈ rangeH) (i : Site) :
    AnalyticAt ℝ (B y h i) 0 := ((stage_smooth i).contDiffAt.comp 0 (analytic_input hf hh)).analyticAt

theorem forcing (hf : Family δ ρ r y) (hh : h ∈ rangeH) (hn : J (N y h) 0 0 0 n) :
    ∃ l m g k j, J (D y h 0) 0 l m g ∧ J (D y h 1) 0 (-2*l) 0 k ∧
      J (D y h 2) 0 l (-m) j ∧ g+k+j = -3*n := by
  have ha : ContDiffAt ℝ ⊤ (fun v => dose (inputStage v) 0)
      ((h,ray 0),y (h,ray 0)) := by rw [ray_zero,hf.ref h hh]; exact dose_smooth h 0
  have hb : AnalyticAt ℝ (D y h 0) 0 :=
    by
      have hu : AnalyticAt ℝ (fun t => dose (stage h (ray t) (w (y (h,ray t)))) 0) 0 :=
        (ha.comp 0 (g := fun v => dose (inputStage v) 0) (analytic_input hf hh)).analyticAt
      exact hu.sub hn.analytic
  obtain ⟨l,m,g,hg⟩ := J.expand hb
  rw [show D y h 0 0 = 0 by simp [D,rate,ray_zero,hf.ref h hh]] at hg
  have hj : J (D y h 2) 0 l (-m) (-((-1)^3*g)) := by
    refine (((hg.pre (-1)).scale (-1)).change (by ring) (by ring) (by ring) (by ring)).congr ?_
    filter_upwards [local_ray hf hh] with t ht
    have he : ray (-t) = swap 2 (ray t) := (ray_swap t).symm
    simp only [D,rate,neg_one_mul,ht.2,w_mirror]
    rw [he,stage_swap,dose_reverse,sub_zero]
    simp only [mirror]
    ring
  refine ⟨l,m,g,-3*n-g-(-((-1)^3*g)),_,hg,?_,hj,by ring⟩
  refine ((((hn.scale (-3)).sub hg).sub hj).change (by ring) (by ring) (by ring) rfl).congr ?_
  exact Eventually.of_forall fun t => by linarith only [forcing_sum y h t]

theorem stage_curve (hf : Family δ ρ r y) (hh : h ∈ rangeH) {i : Site}
    (hw : C (W y h i) u v a f) (hd : J (D y h i) 0 l m n) :
    C (B y h i) u (v-h*l) (a-h*(h*l^2/2-v*l)) (f-h*(m+u*l)) := by
  apply hw.prestage hd
  filter_upwards [local_ray hf hh] with t ht
  have he := congrFun (congrArg Prod.fst ht.1) i
  simp only [residual,Prod.fst_zero,Pi.zero_apply] at he
  unfold B W D rate stage at *
  linear_combination (h:ℂ)*he

set_option maxHeartbeats 800000 in
theorem projected (hf : Family δ ρ r y) (hh : h ∈ rangeH)
    (h0 : C (W y h 0) u v a f) (h1 : C (W y h 1) 0 (-2*v) b 0)
    (h2 : C (W y h 2) (-u) v a (-f)) (hn : J (N y h) 0 0 0 n)
    {g k j : ℝ} (hg : J (D y h 0) 0 l m g) (hk : J (D y h 1) 0 (-2*l) 0 k)
    (hj : J (D y h 2) 0 l (-m) j) :
    (10-3*h)*l = -3*v ∧ (10-3*h)*m = -3*(f-u*v) := by
  have hA := stage_curve hf hh h0 hg
  have hB := stage_curve hf hh h1 hk
  have hC := stage_curve hf hh h2 hj
  obtain ⟨_,ha⟩ := hA.pair hC (world hf hh _) (world hf hh _)
  obtain ⟨_,hb⟩ := hA.pair hB (world hf hh _) (world hf hh _)
  have he := (((ha.add hb).div 30).sub hn).matching hg (fun _ => rfl)
  exact ⟨by linarith only [he.2.1],by linarith only [he.2.2.1]⟩

end TriOctagon.D1
