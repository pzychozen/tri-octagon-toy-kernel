module

public import TriOctagon.Meetings

/-! SPHERE §7. Signed parameters on entire supporting lines. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Meetings

def other (l : Label) : Label :=
  let (p,i,b) := l
  match i.val with
  | 0 => (p,0,!b)
  | 1 => (p,2,b)
  | 2 => (p,1,b)
  | 3 => (p,5,b)
  | 4 => (p,6,b)
  | 5 => (p,3,b)
  | _ => (p,4,b)

theorem other_pairs : ∀ l, other (other l) = l ∧ other l ≠ l := by decide

theorem opposite (l : Label) (t : ℝ) : position (-t) l = position t (other l) := by
  rcases l with ⟨p,i,b⟩
  fin_cases i <;> cases b <;>
    norm_num [position,other,abscissa,magnitude,positive,kind,sign,height,diagM,diagP,
      sub_eq_add_neg]

def supportLine (l : Label) := Set.range (fun t : ℝ => position t l)

theorem affine_position (t : ℝ) (l : Label) :
    position t l = position 0 l + t • (position 1 l - position 0 l) := by
  rcases l with ⟨p,i,b⟩
  have h (x y z w : ℝ) :
      chart p (x+t*(y-x)) (z+t*(w-z)) =
      chart p x z + t • (chart p y w - chart p x z) := by
    fin_cases p <;> norm_num [chart, Shell.panel, Prod.ext_iff] <;>
      repeat' first | constructor | ring1
  simp only [position]
  rw [← h]
  congr 1 <;> fin_cases i <;> cases b <;>
    norm_num [abscissa,magnitude,kind,positive,sign,height,diagM,diagP] <;> ring

theorem along_line (t u : ℝ) (l : Label) :
    Shell.distanceSq (position t l) (position u l) = ((t-u)/2)^2 := by
  have hs : r^2 = 2 := Real.sq_sqrt (by norm_num)
  rcases l with ⟨p,i,b⟩
  simp only [position, chart, Shell.panel_isometry]
  fin_cases i <;> cases b <;>
    norm_num [abscissa,magnitude,kind,positive,sign,height,diagM,diagP] <;>
    first | ring1 | linear_combination ((t-u)^2/8)*hs

theorem meeting_parameter {l k : Label} {t u : ℝ} (h : position t l = position u k) :
    u = t ∨ u = -t := by
  have he := common_radius t l
  rw [h, common_radius] at he
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith : u^2 = t^2)

theorem same_line (l k : Label) :
    supportLine l = supportLine k ↔ l = k ∨ l = other k := by
  constructor
  · intro h
    have hr : Regular 2 := by
      refine ⟨by norm_num,fun e => ?_⟩
      fin_cases e <;> norm_num [event,r] <;> linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]
    have hm : position 2 l ∈ supportLine k := h ▸ Set.mem_range_self (f := fun t => position t l) 2
    obtain ⟨u,hu⟩ := hm
    dsimp only at hu
    rcases meeting_parameter hu.symm with rfl|rfl
    · exact Or.inl (distinct hr hu.symm)
    · rw [opposite] at hu
      exact Or.inr (distinct hr hu.symm)
  · rintro (rfl|rfl)
    · rfl
    · apply Set.ext
      intro x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨-t,opposite k t⟩
      · rintro ⟨t,rfl⟩
        exact ⟨-t,by dsimp only; rw [← opposite,neg_neg]⟩

/-- A second entire geometric line contains this point on the outward ray. -/
def Meets (l : Label) (t : ℝ) : Prop :=
  ∃ k : Label, supportLine l ≠ supportLine k ∧ position t l ∈ supportLine k

theorem event_on_every_ray (l : Label) (e : Event) : Meets l (event e) := by
  have hc := multiplicity e (key e l)
  let a := Finset.univ.filter (fun k => key e k = key e l)
  have hcard : 1 < a.card := by unfold a; rw [hc]; split <;> decide
  have hf : ∃ k ∈ a, k ≠ l := by
    by_contra! h
    have hs : a ⊆ {l} := fun k hk => Finset.mem_singleton.mpr (h k hk)
    exact not_lt.mpr ((Finset.card_le_card hs).trans (by simp)) hcard
  obtain ⟨k,hk,hn⟩ := hf
  have he : position (event e) k = position (event e) l := by
    rw [factorization,factorization,(Finset.mem_filter.mp hk).2]
  refine ⟨k,?_,event e,he⟩
  intro h
  rcases (same_line l k).mp h with eq|eq
  · exact hn eq.symm
  rw [eq,← opposite] at he
  have hd := along_line (event e) (-(event e)) k
  rw [he] at hd
  have hp : 0 < event e := by
    obtain ⟨h1,h2,h3⟩ := event_order
    fin_cases e <;> norm_num <;> linarith
  simp [Shell.distanceSq] at hd
  nlinarith

theorem ray_catalogue (l : Label) (t : ℝ) (ht : event 0 ≤ t) :
    Meets l t ↔ ∃ e, t = event e := by
  constructor
  · rintro ⟨k,hk,u,hu⟩
    dsimp only at hu
    by_contra! hn
    have hr : Regular t := ⟨event_order.1.trans_le ht,hn⟩
    apply hk
    rw [same_line]
    rcases meeting_parameter hu.symm with rfl|rfl
    · exact Or.inl (distinct hr hu.symm)
    · rw [opposite] at hu
      exact Or.inr (distinct hr hu.symm)
  · rintro ⟨e,rfl⟩
    exact event_on_every_ray l e

theorem later_iff (l : Label) (t : ℝ) :
    event 0 < t ∧ Meets l t ↔ t = event 1 ∨ t = event 2 := by
  obtain ⟨_,ha,hb⟩ := event_order
  constructor
  · rintro ⟨ht,hm⟩
    obtain ⟨e,rfl⟩ := (ray_catalogue l t ht.le).mp hm
    fin_cases e
    · exact False.elim (lt_irrefl _ ht)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨ha,event_on_every_ray l 1⟩
    · exact ⟨ha.trans hb,event_on_every_ray l 2⟩

theorem first_last (l : Label) :
    IsLeast {t | event 0 < t ∧ Meets l t} (event 1) ∧
    IsGreatest {t | event 0 < t ∧ Meets l t} (event 2) := by
  have hb := event_order.2.2.le
  constructor
  · refine ⟨(later_iff _ _).mpr (Or.inl rfl),fun t ht => ?_⟩
    rcases (later_iff _ _).mp ht with rfl|rfl
    · exact le_rfl
    · exact hb
  · refine ⟨(later_iff _ _).mpr (Or.inr rfl),fun t ht => ?_⟩
    rcases (later_iff _ _).mp ht with rfl|rfl
    · exact hb
    · exact le_rfl

end TriOctagon.Meetings
