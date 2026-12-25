module

public import TriOctagon.Shell
public import TriOctagon.Boundary
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Supporting-line exits on the welded shell

The coordinate t here is twice the paper's offset divided by width.
The panel origin and axes are the same as in Shell. Each panel owns its
right-hand seam, both horizontal lines and four chamfers.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Meetings

abbrev Label := Fin 3 × Fin 7 × Bool
abbrev Site := Fin 3 × Fin 3 × Bool
abbrev Event := Fin 3
def r := Real.sqrt 2
def event (e : Event) : ℝ := if e = 0 then r-1 else if e = 1 then 1 else r+1

theorem event_order : 0 < event 0 ∧ event 0 < event 1 ∧ event 1 < event 2 := by
  norm_num [event, r]
  constructor <;> linarith [Shell.sqrt2_bounds.1, Shell.sqrt2_bounds.2]

theorem physical_offsets (w : ℝ) :
    event 0 * w/2 = Boundary.halfEdge w ∧ event 1 * w/2 = Boundary.eventA w ∧
    event 2 * w/2 = Boundary.eventB w := by
  norm_num [event, r, Boundary.eventA, Boundary.eventB, Boundary.halfEdge]
  exact Or.inl (by ring)

def chart (p : Fin 3) (x z : ℝ) := Shell.panel p (x/2) (z/2)

theorem weld (p : Fin 3) (z : ℝ) : chart p (-1) z = chart (p+2) 1 z := by
  fin_cases p <;> norm_num [chart, Shell.panel, Fin.add_def, Fin.ext_iff] <;>
    ring

/-- After replacing every left seam by the preceding right seam, equality
of ambient points forces equality of all three chart coordinates. -/
theorem chart_unique {p q : Fin 3} {x y z w : ℝ} (hx : x ≠ -1) (hy : y ≠ -1)
    (he : chart p x z = chart q y w) : p = q ∧ x = y ∧ z = w := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have a := congrArg Prod.fst he
  have b := congrArg (fun P => P.2.1) he
  have c := congrArg (fun P => P.2.2) he
  have reduce (i : Fin 3) (u v : ℝ) :
      (chart i u v).2.1 = Real.sqrt 3 * (if i = 0 then (1-u)/4 else if i = 1 then 0 else (1+u)/4) := by
    fin_cases i <;> norm_num [chart,Shell.panel] <;> ring
  rw [reduce,reduce,mul_right_inj' hp.ne'] at b
  fin_cases p <;> fin_cases q <;> norm_num [chart, Shell.panel, Fin.ext_iff] at a b c ⊢ <;>
    first | exact ⟨by linarith, by linarith⟩ | exact False.elim (hx (by linarith))
          | exact False.elim (hy (by linarith))

def sign (s : Bool) : ℝ := if s then 1 else -1
def diagP (t : ℝ) := (1+t)*r/2
def diagM (t : ℝ) := (1-t)*r/2
def kind (i : Fin 7) : Fin 4 :=
  match i.val with
  | 0 => 0
  | 1 | 2 => 1
  | 3 | 4 => 2
  | _ => 3

def positive (i : Fin 7) := decide (i = 0 ∨ i.val % 2 = 1)

def magnitude (t : ℝ) (j : Fin 4) :=
  match j.val with
  | 0 => 1
  | 1 => t
  | 2 => diagP t
  | _ => diagM t

def height (t : ℝ) (i : Fin 7) : ℝ :=
  match (kind i).val with
  | 0 => t
  | 1 => 1
  | 2 => diagM t
  | _ => diagP t

def abscissa (t : ℝ) (i : Fin 7) := sign (positive i) * magnitude t (kind i)
def position (t : ℝ) (l : Label) :=
  chart l.1 (abscissa t l.2.1) (sign l.2.2 * height t l.2.1)

private theorem sq_r : r^2 = 2 := Real.sq_sqrt (by norm_num)

theorem common_radius (t : ℝ) (l : Label) :
    Shell.distanceSq (position t l) (0,Real.sqrt 3/6,0) = 1/3 + (t/2)^2 := by
  have localSq : (abscissa t l.2.1)^2 + (sign l.2.2 * height t l.2.1)^2 = 1+t^2 := by
    rcases l with ⟨p,i,s⟩
    fin_cases i <;> cases s <;>
      norm_num [abscissa, positive, magnitude, sign, height, kind, diagP, diagM] <;>
      first | ring1 | linear_combination ((1+t^2)/2) * sq_r
  have h (p : Fin 3) (x z : ℝ) :
      Shell.distanceSq (chart p x z) (0,Real.sqrt 3/6,0) = 1/12 + (x^2+z^2)/4 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    fin_cases p <;> simp only [Shell.distanceSq, chart, Shell.panel] <;>
      norm_num <;> ring_nf <;> rw [hs] <;> ring
  rw [position, h, localSq]
  ring

theorem radius_injective {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : (1:ℝ)/3 + (t/2)^2 = 1/3 + (u/2)^2) : t = u := by
  nlinarith

def Regular (t : ℝ) := 0 < t ∧ ∀ e : Event, t ≠ event e

private theorem nonzero_lengths {t : ℝ} (h : Regular t) :
    t ≠ 0 ∧ diagP t ≠ 0 ∧ diagM t ≠ 0 := by
  have hr : r ≠ 0 := by nlinarith [sq_r]
  have ht : t ≠ 1 := h.2 1
  refine ⟨h.1.ne', ?_, ?_⟩
  · unfold diagP
    exact div_ne_zero (mul_ne_zero (by linarith [h.1]) hr) (by norm_num)
  · unfold diagM
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.symm) hr) (by norm_num)

private theorem squares_unique {t : ℝ} (h : Regular t) :
    Function.Injective (fun j => (magnitude t j)^2) := by
  have pos := h.1
  have h₀ : t ≠ r-1 := h.2 0
  have h₁ : t ≠ 1 := h.2 1
  have h₂ : t ≠ r+1 := h.2 2
  have hr : 1 < r := by unfold r; linarith [Shell.sqrt2_bounds.1]
  have p : (diagP t)^2 = (1+t)^2/2 := by
    unfold diagP
    linear_combination ((1+t)^2/4) * sq_r
  have m : (diagM t)^2 = (1-t)^2/2 := by
    unfold diagM
    linear_combination ((1-t)^2/4) * sq_r
  have ha : t^2 + 2*t - 1 ≠ 0 := by
    have n := mul_ne_zero (sub_ne_zero.mpr h₀) (show t+1+r ≠ 0 by linarith)
    intro he
    apply n
    nlinarith [sq_r]
  have hb : t^2 - 2*t - 1 ≠ 0 := by
    have n := mul_ne_zero (sub_ne_zero.mpr h₂) (show t-1+r ≠ 0 by linarith)
    intro he
    apply n
    nlinarith [sq_r]
  have a : (1:ℝ) ≠ t^2 := by intro he; apply h₁; nlinarith
  have b : (1:ℝ) ≠ diagP t ^ 2 := by intro he; apply ha; nlinarith
  have c : (1:ℝ) ≠ diagM t ^ 2 := by intro he; apply hb; nlinarith
  have d : t^2 ≠ diagP t ^ 2 := by intro he; apply hb; nlinarith
  have e : t^2 ≠ diagM t ^ 2 := by intro he; apply ha; nlinarith
  have f : diagP t ^ 2 ≠ diagM t ^ 2 := by intro he; nlinarith
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [magnitude, a,b,c,d,e,f,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]

private theorem signed_equal {s b : Bool} {x : ℝ} (hx : x ≠ 0)
    (he : sign s * x = sign b * x) : s = b := by
  have := (mul_left_inj' hx).mp he
  cases s <;> cases b <;> first | rfl | norm_num [sign] at this

private theorem mag_ne {t : ℝ} (h : Regular t) (j : Fin 4) : magnitude t j ≠ 0 := by
  obtain ⟨a,b,c⟩ := nonzero_lengths h
  fin_cases j <;> norm_num [magnitude, a,b,c]

private theorem height_ne {t : ℝ} (h : Regular t) (i : Fin 7) : height t i ≠ 0 := by
  obtain ⟨a,b,c⟩ := nonzero_lengths h
  fin_cases i <;> norm_num [height,kind,a,b,c]

private theorem x_sq (t : ℝ) (i : Fin 7) : abscissa t i ^ 2 = magnitude t (kind i) ^ 2 := by
  rw [abscissa, mul_pow]
  cases positive i <;> norm_num [sign]

private theorem x_unique {t : ℝ} (h : Regular t) : Function.Injective (abscissa t) := by
  intro i j he
  have hk := squares_unique h (show magnitude t (kind i)^2 = magnitude t (kind j)^2 by
    rw [← x_sq, ← x_sq, he])
  rw [abscissa,abscissa,hk] at he
  have hp := signed_equal (mag_ne h _) he
  have code : ∀ a b : Fin 7, kind a = kind b → positive a = positive b → a = b := by decide
  exact code i j hk hp

private theorem off_left {t : ℝ} (h : Regular t) (i : Fin 7) : abscissa t i ≠ -1 := by
  intro he
  have hk := squares_unique h (show magnitude t (kind i)^2 = magnitude t 0 ^ 2 by
    rw [← x_sq, he]; norm_num [magnitude])
  have code : ∀ a : Fin 7, kind a = 0 → a = 0 := by decide
  rw [code i hk] at he
  norm_num [abscissa,positive,sign,magnitude,kind] at he

theorem distinct {t : ℝ} (h : Regular t) : Function.Injective (position t) := by
  rintro ⟨p,i,s⟩ ⟨q,j,b⟩ he
  change chart p (abscissa t i) (sign s * height t i) =
    chart q (abscissa t j) (sign b * height t j) at he
  obtain ⟨rfl, hx, hz⟩ := chart_unique (off_left h i) (off_left h j) he
  obtain rfl := x_unique h hx
  rw [signed_equal (height_ne h i) hz]

/-! At each event there are six distinct sites per chart after welding.
The second index is 0 at a seam. At the central event the other sites are
the horizontal and vertical endpoints of a cross. -/

def localSite (e : Event) (j : Fin 3) (s : Bool) : ℝ × ℝ :=
  if j = 0 then (1,sign s * event e)
  else if e = 1 then
    if j = 1 then (sign s * r,0) else (0,sign s * r)
  else (if j = 1 then event e else -event e,sign s)

def site (e : Event) (k : Site) :=
  let a := localSite e k.2.1 k.2.2
  chart k.1 a.1 a.2

def key (e : Event) (l : Label) : Site :=
  let (p,i,s) := l
  if e = 0 then
    match i.val with
    | 0 | 3 => (p,0,s)
    | 4 => (p+2,0,s)
    | 1 | 5 => (p,1,s)
    | _ => (p,2,s)
  else if e = 1 then
    match i.val with
    | 0 | 1 => (p,0,s)
    | 2 => (p+2,0,s)
    | 3 => (p,1,true)
    | 4 => (p,1,false)
    | _ => (p,2,s)
  else
    match i.val with
    | 0 | 6 => (p,0,s)
    | 5 => (p+2,0,s)
    | 1 => (p,1,s)
    | 2 => (p,2,s)
    | 3 => (p,1,!s)
    | _ => (p,2,!s)

private theorem diagonal_values :
    diagP (event 0) = 1 ∧ diagM (event 0) = event 0 ∧
    diagP (event 1) = r ∧ diagM (event 1) = 0 ∧
    diagP (event 2) = event 2 ∧ diagM (event 2) = -1 := by
  norm_num [event, diagP, diagM]
  repeat' first | constructor | nlinarith [sq_r]

set_option maxHeartbeats 1200000 in
theorem factorization (e : Event) (l : Label) :
    position (event e) l = site e (key e l) := by
  rcases l with ⟨p,i,s⟩
  obtain ⟨a,b,c,d,f,g⟩ := diagonal_values
  fin_cases e <;> fin_cases i <;> cases s <;>
    norm_num [key,position,site,localSite,abscissa,height,magnitude,kind,positive,sign,
      a,b,c,d,f,g,weld] <;> norm_num [event,weld]

private theorem canonical (e : Event) (j : Fin 3) (s : Bool) : (localSite e j s).1 ≠ -1 := by
  fin_cases e <;> fin_cases j <;> cases s <;> norm_num [localSite, event, r, sign] <;>
    intro he <;> linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]

set_option maxHeartbeats 2000000 in
private theorem local_unique (e : Event) (j k : Fin 3) (s b : Bool)
    (he : localSite e j s = localSite e k b) : j = k ∧ s = b := by
  fin_cases e <;> fin_cases j <;> fin_cases k <;> cases s <;> cases b <;>
    first | exact ⟨rfl,rfl⟩ | norm_num [localSite,event,r,sign] at he
  all_goals exfalso; linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]

theorem sites_distinct (e : Event) : Function.Injective (site e) := by
  rintro ⟨p,i,s⟩ ⟨q,j,b⟩ he
  obtain ⟨rfl,hx,hz⟩ := chart_unique (canonical e i s) (canonical e j b) he
  obtain ⟨rfl,rfl⟩ := local_unique e i j s b (Prod.ext hx hz)
  rfl

theorem same_site (e : Event) (l : Label) (k : Site) :
    position (event e) l = site e k ↔ key e l = k := by
  rw [factorization, (sites_distinct e).eq_iff]

set_option maxHeartbeats 5000000 in
theorem multiplicity : ∀ e : Event, ∀ k : Site,
    (Finset.univ.filter (fun l => key e l = k)).card = if k.2.1 = 0 then 3 else 2 := by
  decide

theorem position_multiplicity (e : Event) (k : Site) :
    (Finset.univ.filter (fun l => position (event e) l = site e k)).card =
      if k.2.1 = 0 then 3 else 2 := by
  simp only [same_site]
  exact multiplicity e k

theorem sites_used (e : Event) (k : Site) : ∃ l, position (event e) l = site e k := by
  have h : 0 < (Finset.univ.filter (fun l => position (event e) l = site e k)).card := by
    rw [position_multiplicity]
    split <;> decide
  obtain ⟨l,hl⟩ := Finset.card_pos.mp h
  exact ⟨l,(Finset.mem_filter.mp hl).2⟩

theorem event_counts (e : Event) :
    (Finset.univ.image (position (event e))).card = 18 ∧
    (Finset.univ.filter (fun k : Site => k.2.1 = 0)).card = 6 ∧
    (Finset.univ.filter (fun k : Site => k.2.1 ≠ 0)).card = 12 := by
  have h : Finset.univ.image (position (event e)) = Finset.univ.image (site e) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨_,(factorization e l).symm⟩
    · rintro ⟨k,rfl⟩
      exact sites_used e k
  rw [h,Finset.card_image_of_injective _ (sites_distinct e)]
  decide

theorem exactly_three {t : ℝ} (ht : event 0 ≤ t) :
    (Finset.univ.image (position t)).card =
      if (∃ e, t = event e) then 18 else 42 := by
  split
  · rename_i he
    obtain ⟨e,rfl⟩ := he
    exact (event_counts e).1
  · rename_i he
    have hr : Regular t := ⟨event_order.1.trans_le ht, fun e h => he ⟨e,h⟩⟩
    rw [Finset.card_image_of_injective _ (distinct hr)]
    decide

end TriOctagon.Meetings
