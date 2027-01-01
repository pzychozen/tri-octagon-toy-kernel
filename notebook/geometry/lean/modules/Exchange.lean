import Radius

/-! A closed deformation exchanges the two saturating observation origins.
The parameter is a path through state space, independent of native time. -/
noncomputable section
namespace TriOctagon.VesicaExchange
open Readouts Native VesicaOrigins VesicaDeform

def turn (s : ℝ) : ℂ := Complex.exp (s * Complex.I)
def loop (s : ℝ) : Triad := deform (turn s)

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop
theorem turn_unit (s : ℝ) : ‖turn s‖ = 1 := by simp [turn]
theorem start : turn 0 = 1 := by simp [turn]
theorem finish : turn Real.pi = -1 := Complex.exp_pi_mul_I

theorem continuous_loop : Continuous loop := by
  unfold loop deform
  exact continuous_pi (fun i => by have := continuous_turn; fun_prop)

theorem returns : loop Real.pi = loop 0 := by
  unfold loop
  rw [finish,start]
  exact VesicaDeform.even 1

theorem avoids (s : ℝ) : ¬ equisided (loop s) := by
  rw [← merger,split,loop,discriminant,sq_eq_zero_iff]
  exact Complex.exp_ne_zero _

theorem pair (s : ℝ) (p : ℂ) :
    optimal (loop s) p ↔ p = turn s ∨ p = -turn s := by
  rw [(two_origins _ (avoids s)).2, ← all_roots,complete,loop,mean_zero,
      sub_zero,discriminant,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),
      sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]

theorem lift :
    Continuous turn ∧ (∀ s, optimal (loop s) (turn s)) ∧ turn Real.pi ≠ turn 0 := by
  refine ⟨continuous_turn,fun s => (pair _ _).mpr (Or.inl rfl),?_⟩
  rw [start,finish]
  norm_num

def segment := Set.Icc (0:ℝ) Real.pi

theorem exchange (p : ℝ → ℂ) (hc : ContinuousOn p segment)
    (hp : ∀ s ∈ segment, optimal (loop s) (p s)) :
    p Real.pi = -p 0 := by
  let d (s : ℝ) := ‖p s - turn s‖
  have h : ContinuousOn d segment := (hc.sub continuous_turn.continuousOn).norm
  have range (s : ℝ) (hs : s ∈ segment) : d s = 0 ∨ d s = 2 := by
    rcases (pair _ _).mp (hp s hs) with a|a
    · left; simp [d,a]
    · right
      change ‖p s - turn s‖ = 2
      rw [a,show -turn s - turn s = -(2:ℂ)*turn s by ring,norm_mul,turn_unit]
      norm_num
  have impossible : ¬ ∃ s ∈ segment, d s = 1 := by
    rintro ⟨s,hs,e⟩
    rcases range s hs with r|r <;> linarith
  have same : d 0 = d Real.pi := by
    have hl := range 0 ⟨le_rfl,Real.pi_pos.le⟩
    have hr := range Real.pi ⟨Real.pi_pos.le,le_rfl⟩
    rcases hl with a|a <;> rcases hr with b|b
    · exact a.trans b.symm
    · exact False.elim (impossible (intermediate_value_Icc Real.pi_pos.le h
        (show (1:ℝ) ∈ Set.Icc (d 0) (d Real.pi) by rw [a,b];norm_num)))
    · exact False.elim (impossible (intermediate_value_Icc' Real.pi_pos.le h
        (show (1:ℝ) ∈ Set.Icc (d Real.pi) (d 0) by rw [a,b];norm_num)))
    · exact a.trans b.symm
  have a := (pair _ _).mp (hp 0 ⟨le_rfl,Real.pi_pos.le⟩)
  have b := (pair _ _).mp (hp Real.pi ⟨Real.pi_pos.le,le_rfl⟩)
  rw [start] at a
  rw [finish] at b
  unfold d at same
  rw [start,finish] at same
  rcases a with a|a <;> rcases b with b|b <;>
    norm_num [a,b,show (-1:ℂ)-1 = -2 by ring,show (1:ℂ)+1 = 2 by ring] at same <;> norm_num [a,b]

theorem no_continuous_choice (pick : Triad → ℂ)
    (hc : ContinuousOn pick {z | ¬ equisided z}) :
    ¬ ∀ z, ¬ equisided z → optimal z (pick z) := by
  intro h
  have cp : ContinuousOn (pick ∘ loop) segment :=
    hc.comp continuous_loop.continuousOn (fun s _ => avoids s)
  have eq := exchange _ cp (fun s _ => h _ (avoids s))
  simp only [Function.comp_apply,returns] at eq
  have a := (pair _ _).mp (h _ (avoids 0))
  rw [start] at a
  rcases a with a|a <;> norm_num [a] at eq


def scaled (r : ℂ) (s : ℝ) : Triad := deform (r * turn s)

theorem scaled_continuous (r : ℂ) : Continuous (scaled r) := by
  unfold scaled deform
  exact continuous_pi (fun i => by have := continuous_turn; fun_prop)

theorem scaled_returns (r : ℂ) : scaled r Real.pi = scaled r 0 := by
  rw [scaled, scaled, finish, start, mul_neg, VesicaDeform.even]

theorem scaled_exchange (r : ℂ) (hr : r ≠ 0) (p : ℝ → ℂ)
    (hc : ContinuousOn p segment) (hp : ∀ s ∈ segment, optimal (scaled r s) (p s)) :
    p Real.pi = -p 0 := by
  have a : ∀ s ∈ segment, optimal (loop s) (p s / r) := by
    intro s hs
    rw [loop,optimal_iff,div_pow,(optimal_iff _ _).mp (hp s hs),mul_pow]
    field_simp
  have h := exchange (fun s => p s / r) (hc.div_const _) a
  rw [← neg_div] at h
  exact (div_left_inj₀ hr).mp h

theorem obstruction (r : ℂ) (hr : r ≠ 0) (pick : Triad → ℂ)
    (hc : ContinuousOn (pick ∘ scaled r) segment)
    (hp : ∀ s ∈ segment, optimal (scaled r s) (pick (scaled r s))) : False := by
  have h := scaled_exchange r hr _ hc hp
  simp only [Function.comp_apply,scaled_returns] at h
  have zero : pick (scaled r 0) = 0 := by linear_combination h/2
  have a := (optimal_iff _ _).mp (hp 0 ⟨le_rfl,Real.pi_pos.le⟩)
  rw [zero,start,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0)] at a
  exact hr (sq_eq_zero_iff.mp a.symm)


def slice (t : ℝ) : Set Triad :=
  {z | gamma z ≠ 0 ∧ Native309.areaMean z = VesicaAxis.score t}

theorem on_slice {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (s : ℝ) :
    scaled (VesicaRadius.radius t) s ∈ slice t := by
  have h : ‖(VesicaRadius.radius t : ℂ) * turn s‖ = VesicaRadius.radius t := by
    rw [norm_mul,turn_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (VesicaRadius.radius_pos ht)]
  exact ⟨VesicaRadius.signed_nonzero h hu, VesicaRadius.match_score h⟩

theorem selector_iff {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∃ pick : Triad → ℂ, ContinuousOn pick (slice t) ∧
      ∀ z ∈ slice t, optimal z (pick z)) ↔ t = 0 := by
  constructor
  · rintro ⟨pick,hc,hp⟩
    by_contra h
    have ht' := lt_of_le_of_ne ht (Ne.symm h)
    apply obstruction (VesicaRadius.radius t)
      (Complex.ofReal_ne_zero.mpr (VesicaRadius.radius_pos ht').ne') pick
    · exact hc.comp (scaled_continuous _).continuousOn (fun s _ => on_slice ht' hu s)
    · exact fun s _ => hp _ (on_slice ht' hu s)
  · rintro rfl
    refine ⟨fun _ => 0,continuousOn_const,?_⟩
    rintro z ⟨hg,ha⟩
    have hz : ¬ collapsed z := by
      intro h
      apply hg
      simp [gamma,cA,cB,cC,area,← h.1,← h.2]
    refine ⟨positive z hz 0,?_⟩
    rw [show view z 0 = z by funext j; simp [view],ha]
    norm_num [VesicaAxis.score]

#print axioms selector_iff
#print axioms obstruction
#print axioms exchange
#print axioms no_continuous_choice
end TriOctagon.VesicaExchange
