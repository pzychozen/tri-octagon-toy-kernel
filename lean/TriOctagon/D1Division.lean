module

public import TriOctagon.D1Symmetry

/-! Real analytic division by a linear coordinate increment. A slotwise
telescoping series works in the full parameter space, including h. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Filter Topology
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Series (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  FormalMultilinearSeries ℝ X ℝ

def bridge (Q : X →L[ℝ] X) (m : ℕ) {n : ℕ} (j : Fin n) : X →L[ℝ] X :=
  if j.val < m then ContinuousLinearMap.id ℝ X else Q

def dividedSeries (p : Series X) (Q : X →L[ℝ] X) (u : X) : Series X := fun n =>
  ∑ i : Fin (n+1), ((p (n+1)).curryMid i u).compContinuousLinearMap
    (fun j : Fin n => bridge Q i.val (i.succAbove j))

theorem divided_series_identity (p : Series X) (Q : X →L[ℝ] X)
    (u x : X) (t : ℝ) (he : x - Q x = t • u) (n : ℕ) :
    t * dividedSeries p Q u n (fun _ => x) =
      p (n+1) (fun _ => x) - p (n+1) (fun _ => Q x) := by
  let m (b : ℕ) (i : Fin (n+1)) := bridge Q b i x
  have h₀ : m 0 = fun _ => Q x := by funext j; simp [m,bridge]
  have hn : m (n+1) = fun _ => x := by funext j; simp [m,bridge,j.isLt]
  have hstep (i : Fin (n+1)) : Function.update (m i.val) i x = m (i.val+1) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [m,bridge]
    · have ht : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [Function.update_of_ne hj,m,bridge,ht]
  have hfix (i : Fin (n+1)) : Function.update (m i.val) i (Q x) = m i.val := by
    have he' : Q x = m i.val i := by simp [m,bridge]
    rw [he',Function.update_eq_self]
  have hs := Finset.sum_range_sub (fun b => p (n+1) (m b)) (n+1)
  rw [h₀,hn,← Fin.sum_univ_eq_sum_range] at hs
  rw [← hs,dividedSeries,sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.curryMid_apply]
  change t * p (n+1) (i.insertNth u (i.removeNth (m i.val))) = _
  rw [Fin.insertNth_removeNth,← smul_eq_mul,← ContinuousMultilinearMap.map_update_smul,
    ← he,ContinuousMultilinearMap.map_update_sub,hstep,hfix]

theorem divided_series_bound (p : Series X) {Q : X →L[ℝ] X} (hq : ‖Q‖ ≤ 1)
    {u : X} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖dividedSeries p Q u n‖ ≤ (2:ℝ)^n * ‖p (n+1)‖ := by
  have hb (i : Fin (n+1)) (j : Fin n) : ‖bridge Q i.val (i.succAbove j)‖ ≤ 1 := by
    unfold bridge
    split
    · exact ContinuousLinearMap.norm_id_le
    · exact hq
  have hp (i : Fin (n+1)) : (∏ j : Fin n, ‖bridge Q i.val (i.succAbove j)‖) ≤ 1 := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun j : Fin n => ‖bridge Q i.val (i.succAbove j)‖)
      (g := fun _ => (1:ℝ)) (fun _ _ => norm_nonneg _) (fun j _ => hb i j))
  unfold dividedSeries
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+1), ‖p (n+1)‖ := by
        apply Finset.sum_le_sum
        intro i _
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (hp i)).trans ?_)
        refine ((ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_of_le_one_right (norm_nonneg _) hu)).trans ?_
        rw [ContinuousMultilinearMap.norm_curryMid]
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n)))
        (norm_nonneg _)

theorem divided_radius {p : Series X} (hp : 0 < p.radius)
    {Q : X →L[ℝ] X} (hq : ‖Q‖ ≤ 1) {u : X} (hu : ‖u‖ ≤ 1) :
    0 < (dividedSeries p Q u).radius := by
  obtain ⟨r,hr,hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr' : 0 < r := by exact_mod_cast hr
  have hr'' : 0 < (r:ℝ) := by exact_mod_cast hr'
  obtain ⟨C,_,hc⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  refine lt_of_lt_of_le (b := ((r/2:ℝ≥0):ENNReal)) (by positivity)
    ((dividedSeries p Q u).le_radius_of_bound (C/r) ?_)
  intro n
  apply (le_div_iff₀ hr'').mpr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (divided_series_bound p hq hu n) (by positivity)) hr''.le).trans ?_
  convert! hc (n+1) using 1
  push_cast
  rw [pow_succ,div_pow]
  field_simp

theorem linear_division {f : X → ℝ} {a : X} (hf : AnalyticAt ℝ f a)
    {Q : X →L[ℝ] X} (hq : ‖Q‖ ≤ 1) {u : X} (hu : ‖u‖ ≤ 1)
    {l : X → ℝ} (he : ∀ x, x - Q x = l (a+x) • u)
    (hv : ∀ᶠ x in 𝓝 a, l x = 0 → f x = 0)
    (hz : ∀ x, l (a+Q x) = 0) :
    ∃ g : X → ℝ, AnalyticAt ℝ g a ∧ ∀ᶠ x in 𝓝 a, f x = l x * g x := by
  obtain ⟨p,hp⟩ := hf
  let d := dividedSeries p Q u
  have hd := (d.hasFPowerSeriesOnBall (divided_radius hp.radius_pos hq hu)).hasFPowerSeriesAt
  have ht : Tendsto (fun x : X => x-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun x : X => x-a) by fun_prop).tendsto a
  have hq' : Tendsto (fun x : X => Q (x-a)) (𝓝 a) (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using (Q.continuous.tendsto 0).comp ht
  have hq'' : Tendsto (fun x : X => a + Q (x-a)) (𝓝 a) (𝓝 a) :=
    by simpa using hq'.const_add a
  refine ⟨fun x => d.sum (x-a),by simpa using (hd.comp_sub a).analyticAt,?_⟩
  filter_upwards [ht.eventually hp.eventually_hasSum,hq'.eventually hp.eventually_hasSum,
    ht.eventually hd.eventually_hasSum,hq''.eventually hv] with x hs hk hu' hz'
  rw [hz' (hz _)] at hk
  rw [add_sub_cancel] at hs
  rw [zero_add] at hu'
  have hb := (hasSum_nat_add_iff' 1).mpr (hs.sub hk)
  have hc : (fun _ => x-a : Fin 0 → X) = fun _ => Q (x-a) := funext (fun i => Fin.elim0 i)
  simp only [Finset.sum_range_one,hc,sub_self,sub_zero] at hb
  apply hb.unique
  have he' := he (x-a)
  rw [add_sub_cancel] at he'
  exact (hu'.mul_left (l x)).congr_fun
    (fun n => (divided_series_identity p Q u _ _ he' n).symm)

end TriOctagon.D1
