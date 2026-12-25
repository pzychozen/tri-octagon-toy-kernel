module

public import TriOctagon.OriginsSweep
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Recover both angles from the implicit ring equation. Then test the
proposed intertwinement in §5.5, without presupposing a historical map. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real


theorem polar {r x y : ℝ} (hr : 0 < r) (hc : x^2 + y^2 = r^2) :
    ∃ u ∈ Set.Ico 0 (2*π), x = r * cos u ∧ y = r * sin u := by
  have hl : -1 ≤ x/r := by rw [le_div_iff₀ hr]; nlinarith
  have hu : x/r ≤ 1 := by rw [div_le_iff₀ hr]; nlinarith
  have hx : x = r*cos (arccos (x/r)) := by rw [cos_arccos hl hu]; field_simp
  have hy : y^2 = (r*sin (arccos (x/r)))^2 := by
    have ht := sin_sq_add_cos_sq (arccos (x/r))
    rw [cos_arccos hl hu,div_pow] at ht
    field_simp at ht
    nlinarith
  have hs := mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg (x/r))
    (arccos_le_pi _))
  rcases le_or_gt 0 y with h|h
  · exact ⟨arccos (x/r),⟨arccos_nonneg _,by linarith [arccos_le_pi (x/r),pi_pos]⟩,
      hx,by nlinarith⟩
  · have ht : 0 < arccos (x/r) := by rw [arccos_pos,div_lt_iff₀ hr]; nlinarith
    refine ⟨2*π-arccos (x/r),⟨by linarith [arccos_le_pi (x/r),pi_pos],by linarith⟩,?_,?_⟩
    · simpa [Real.cos_sub] using hx
    · rw [Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi]
      nlinarith

variable {a b : ℝ}

theorem full_sweep (ha : b < a) (hb : 0 < b) (p : Pt) :
    Swept (right a b) p ∨ Swept (left a b) p ↔
      (√(radial p) - a)^2+p.2.2^2 = b^2 := by
  rw [← two_profiles]
  refine ⟨fun h => (ring_equation ha hb h).1,?_⟩
  intro h
  obtain ⟨u,hu,hc,hs⟩ := polar hb h
  have hr : √(radial p) = major a b u := by unfold major; linarith
  have hpos : 0 < major a b u := by linarith [major_bound (a:=a) hb u]
  have hr' : radial p = major a b u ^2 := by
    rw [← hr,Real.sq_sqrt (by unfold radial; positivity)]
  obtain ⟨v,hv,hx,hy⟩ := polar hpos (x:=p.1) (y:=p.2.1) hr'
  exact ⟨u,hu,v,⟨hv.1,hv.2.le⟩,Prod.ext hx (Prod.ext hy hs)⟩

/-- Test condition on a punctured domain. Only the positive branch is needed
in the limit argument. -/
def Pairs (a b : ℝ) (f : ℝ → Pt) : Prop :=
  ∀ t : ℝ, t ≠ 0 → OnRing a b (f t) ∧ f (-t) = turn π (f t)

theorem away_from_axis (ha : b < a) (hb : 0 < b) {p : Pt} (h : OnRing a b p) :
    p ≠ turn π p := by
  intro he
  rw [half_turn] at he
  have hx : p.1 = -p.1 := congrArg Prod.fst he
  have hy : p.2.1 = -p.2.1 := congrArg (fun q : Pt => q.2.1) he
  have hl := (ring_equation ha hb h).2
  rw [radial,show p.1 = 0 by linarith,show p.2.1 = 0 by linarith] at hl
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]

/-- Any two-sided continuous extension would put a point of a ring torus
on its rotation axis. This obstruction uses the strict ring condition. -/
theorem no_extension (ha : b < a) (hb : 0 < b) {f : ℝ → Pt} (h : Pairs a b f) :
    ¬ ContinuousAt f 0 := by
  intro hf
  have hs : ContinuousAt (fun t => (√(radial (f t)) - a)^2+(f t).2.2^2) 0 := by
    unfold radial
    fun_prop
  have hs' := hs.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hp : OnRing a b (f 0) := by
    rw [two_profiles,full_sweep ha hb]
    apply tendsto_nhds_unique hs' (tendsto_const_nhds.congr' _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ring_equation ha hb (h t ht).1).1.symm
  apply away_from_axis ha hb hp
  have hn : ContinuousAt (fun t : ℝ => f (-t)) 0 :=
    ((show ContinuousAt f (-(0:ℝ)) by simpa using hf).comp (f:=fun t : ℝ => -t)
      continuousAt_id.neg)
  have hq : ContinuousAt (fun t => turn π (f t)) 0 := by unfold turn; fun_prop
  have hn' : Tendsto (fun t => f (-t)) (𝓝[≠] 0) (𝓝 (f 0)) := by
    simpa using hn.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply tendsto_nhds_unique hn' ((hq.tendsto.mono_left nhdsWithin_le_nhds).congr' _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h t ht).2.symm

def examplePair (a b t : ℝ) := if 0 < t then right a b 0 else left a b 0

/-- The punctured relation itself admits every choice of ring radii. -/
theorem possible (a b : ℝ) : Pairs a b (examplePair a b) := by
  have h₁ : OnRing a b (right a b 0) :=
    ⟨0,⟨le_rfl,by positivity⟩,0,⟨le_rfl,by positivity⟩,by simp [right,point]⟩
  have h₂ : OnRing a b (left a b 0) :=
    ⟨0,⟨le_rfl,by positivity⟩,π,⟨pi_pos.le,by linarith [pi_pos]⟩,by simp [left,point]⟩
  intro t ht
  rcases lt_or_gt_of_ne ht with h|h
  · rw [examplePair,examplePair,ite_eq_right (not_lt.mpr h.le),ite_eq_left (by linarith)]
    exact ⟨h₂,(half_profiles a b 0).2.2.symm⟩
  · rw [examplePair,examplePair,ite_eq_left h,ite_eq_right (by linarith)]
    exact ⟨h₁,(half_profiles a b 0).2.1.symm⟩

end TriOctagon.OriginsProbe
