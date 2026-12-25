module

public import TriOctagon.RealClosure

/-!
# The minimum raw-entry counts on the admitted domain

An edge is indexed by its omitted site and oriented in increasing label order.
Every dictionary includes the three labelled intensities for free.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Bearings Coherence
open scoped Real ComplexConjugate

abbrev Entry := Site × Bool
def lo (e : Site) : Site := if e = 0 then 1 else 0
def hi (e : Site) : Site := if e = 2 then 1 else 2
def read (x : Tri) (p : Entry) : ℝ :=
  if p.2 then (conj (x (lo p.1)) * x (hi p.1)).im else realGram x (lo p.1) (hi p.1)

def signed : Finset Entry := {(2,true),(1,true)}
def reals : Finset Entry := {(0,false),(1,false),(2,false)}
def Agree (D : Finset Entry) (x y : Tri) : Prop :=
  intensities x = intensities y ∧ ∀ p ∈ D, read x p = read y p

/-- Fibre criterion for a deterministic update and the three readouts. -/
def Sufficient (D : Finset Entry) : Prop :=
  ∀ x y : Tri, Admitted x → Admitted y → Agree D x y →
    Agree D (phaseStep x) (phaseStep y) ∧ edge x = edge y ∧
    potential x = potential y ∧ prestageSq x = prestageSq y

theorem signed_agree (x y : Tri) : Agree signed x y ↔ keep x = keep y := by
  constructor
  · intro h
    exact Prod.ext h.1 (Prod.ext (h.2 (2,true) (by decide)) (h.2 (1,true) (by decide)))
  · intro h
    refine ⟨congrArg Prod.fst h,?_⟩
    intro p hp
    simp only [signed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact congrArg (fun a : Data => a.2.1) h
    · exact congrArg (fun a : Data => a.2.2) h

theorem signed_sufficient : Sufficient signed := by
  intro x y hx hy h
  have he := (signed_agree x y).mp h
  obtain ⟨hx₁,hx₂,hx₃⟩ := retention hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := retention hy
  rw [signed_agree,← autonomous hx,← autonomous hy,← hx₁,← hx₂,← hx₃,he]
  exact ⟨rfl,hy₁,hy₂,hy₃⟩

theorem real_agree (x y : Tri) : Agree reals x y ↔ realGram x = realGram y := by
  constructor
  · intro h
    funext i j
    by_cases hij : i = j
    · subst j
      rw [real_diagonal,real_diagonal,h.1]
    have he : ∀ e : Site, (e,false) ∈ reals := by decide
    have hm (e : Site) : realGram x (lo e) (hi e) = realGram y (lo e) (hi e) := h.2 _ (he e)
    have hall : ∀ i j : Site, i ≠ j → ∃ e : Site,
        (i = lo e ∧ j = hi e) ∨ (i = hi e ∧ j = lo e) := by decide
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hall i j hij
    · exact hm e
    · rw [real_symmetric x,real_symmetric y,hm]
  · intro h
    refine ⟨(real_energy h).1,?_⟩
    intro p hp
    have he : ∀ q ∈ reals, q.2 = false := by decide
    simp [read,he p hp,h]

theorem reals_sufficient : Sufficient reals := by
  intro x y _ hy h
  have he := (real_agree x y).mp h
  exact ⟨(real_agree _ _).mpr (real_closed he hy),(real_energy he).2⟩

private def t := π/24
private def tilt (e : Site) (s : ℝ) : Tri :=
  fun i => if i = e then 1 else if i = lo e then rotor t else rotor s

private theorem labels (e : Site) : lo e ≠ e ∧ hi e ≠ e ∧ hi e ≠ lo e := by revert e; decide

private theorem tilt_unit (e i : Site) (s : ℝ) : ‖tilt e s i‖ = 1 := by
  unfold tilt
  split_ifs <;> simp [rotor_norm]

private theorem tilt_admitted (e : Site) (s : ℝ) (hs : s = t ∨ s = -t) :
    Admitted (tilt e s) := by
  refine ⟨-t,?_⟩
  change ∀ p : Site, 9/10 ≤ ‖tilt e s p‖ ∧ ‖tilt e s p‖ ≤ 11/10 ∧
    ∃ θ ∈ Set.Icc (-t) (-t+π/12), tilt e s p = (‖tilt e s p‖:ℂ)*rotor θ
  intro p
  have hu := tilt_unit e p s
  simp only [hu,Complex.ofReal_one,one_mul]
  refine ⟨by norm_num,by norm_num,?_⟩
  have h : 0 < t := by unfold t; positivity
  have ht : -t + π/12 = t := by unfold t; ring
  rw [ht]
  unfold tilt
  split_ifs
  · exact ⟨0,⟨by linarith,by linarith⟩,rotor_zero.symm⟩
  · exact ⟨t,⟨by linarith,le_rfl⟩,rfl⟩
  · exact ⟨s,by rcases hs with rfl|rfl <;> constructor <;> linarith,rfl⟩

private theorem t_pos : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold t; positivity) (by unfold t; linarith [Real.pi_pos])

private theorem aligned (e : Site) : tilt e t (lo e) = rotor t ∧ tilt e t (hi e) = rotor t := by
  simp [tilt,(labels e).1,(labels e).2.1]

/-- Both types of entry on the chosen edge agree, even though a different
edge has positive energy in just one of the two states. -/
theorem single_fails (p : Entry) {D : Finset Entry} (hp : D ⊆ {p}) : ¬ Sufficient D := by
  intro h
  let e := p.1
  have he : Agree D (tilt e t) (fun _ => 1) := by
    refine ⟨by funext i; simp [intensities,tilt_unit],?_⟩
    intro q hq
    have hq' := Finset.mem_singleton.mp (hp hq)
    subst q
    have hm : rotor t * conj (rotor t) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,rotor_norm]
      norm_num
    simp only [e,read,realGram,raw,(aligned p.1).1,(aligned p.1).2,hm,mul_comm (conj (rotor t))]
    simp
  have hn : 1 ≠ rotor t := by
    intro hh
    have ho := congrArg Complex.im hh
    rw [Complex.one_im,(rotor_coord t).2] at ho
    exact t_pos.ne ho
  have hd := (h _ _ (tilt_admitted e t (Or.inl rfl)) unit_witness he).2.1
  have hg := congrFun (congrFun hd e) (lo e)
  simp only [edge,(aligned e).1,show tilt e t e = 1 by simp [tilt]] at hg
  exact (ne_of_gt (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)) (by simpa using hg)

theorem signed_minimum : Sufficient signed ∧ signed.card = 2 ∧
    ∀ D, Sufficient D → 2 ≤ D.card := by
  refine ⟨signed_sufficient,by decide,?_⟩
  intro D h
  by_contra! hn
  obtain ⟨p,hp⟩ := Finset.card_le_one_iff_subset_singleton.mp (show D.card ≤ 1 by omega)
  exact single_fails p hp h

private theorem centre_equal (e i : Site) :
    realGram (tilt e t) e i = realGram (tilt e (-t)) e i := by
  simp [realGram,raw,tilt]
  split_ifs <;> simp [(rotor_coord _).1]

private theorem other_equal {e f : Site} (hf : f ≠ e) :
    realGram (tilt e t) (lo f) (hi f) = realGram (tilt e (-t)) (lo f) (hi f) := by
  have he : ∀ e f : Site, f ≠ e → lo f = e ∨ hi f = e := by decide
  rcases he e f hf with h|h
  · rw [h,centre_equal]
  · rw [h,real_symmetric,real_symmetric (tilt e (-t)),centre_equal]

/-- If a real edge is omitted, reflections around the common vertex agree
on both observed cosines but differ on the omitted edge. -/
theorem real_missing {D : Finset Entry} (hd : D ⊆ reals) (e : Site)
    (ha : (e,false) ∉ D) : ¬ Sufficient D := by
  intro h
  have he : Agree D (tilt e t) (tilt e (-t)) := by
    refine ⟨by funext i; simp [intensities,tilt_unit],?_⟩
    rintro ⟨f,b⟩ hf
    have hb : b = false := (show ∀ p ∈ reals, p.2 = false by decide) (f,b) (hd hf)
    subst b
    exact other_equal (show f ≠ e by rintro rfl; exact ha hf)
  have hd' := (h _ _ (tilt_admitted e t (Or.inl rfl))
    (tilt_admitted e (-t) (Or.inr rfl)) he).2.1
  have hg := congrFun (congrFun hd' (lo e)) (hi e)
  have hn : rotor t ≠ rotor (-t) := by
    intro hh
    have hw := congrArg Complex.im hh
    rw [(rotor_coord _).2,(rotor_coord _).2,Real.sin_neg] at hw
    linarith [t_pos]
  simp only [edge,tilt,(labels e).1,(labels e).2.1,(labels e).2.2,ite_true,ite_false] at hg
  exact (ne_of_gt (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)) (by simpa using hg.symm)

theorem real_minimum : Sufficient reals ∧ reals.card = 3 ∧
    ∀ D, D ⊆ reals → Sufficient D → 3 ≤ D.card := by
  refine ⟨reals_sufficient,by decide,?_⟩
  intro D hd h
  have he : reals ⊆ D := by
    rintro ⟨e,b⟩ hb
    have h' : b = false := (show ∀ p ∈ reals, p.2 = false by decide) (e,b) hb
    subst b
    exact by_contra fun ha => real_missing hd e ha h
  exact (show 3 ≤ reals.card by decide).trans (Finset.card_le_card he)

end TriOctagon.NPC
