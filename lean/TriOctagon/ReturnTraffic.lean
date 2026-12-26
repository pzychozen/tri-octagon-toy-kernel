module

public import TriOctagon.ReturnGates

/-!
The discrete observer added by Lab 047. Time has one recorded sample per tick.
The only comparison is between the arrival at this tick and the new departure.
The polarity bit selects the sign of future winding. It is not a magnetic field.
-/
@[expose] public section
namespace TriOctagon.ReturnTraffic

structure Port where
  upper : Bool
  gap : Fin 3
  deriving DecidableEq

structure Packet where
  source : Port
  turn : ℤ

def destination (p : Packet) : Port :=
  ⟨!p.source.upper, ⟨(Int.toNat (((p.source.gap.val : ℤ) + p.turn) % 3)), by omega⟩⟩

theorem opposite_end (p : Packet) : (destination p).upper ≠ p.source.upper := by
  simp [destination]

theorem direct (g : Port) : (destination ⟨g,0⟩).gap = g.gap := by
  apply Fin.ext
  simp only [destination]
  omega

theorem winding (g : Port) (k : ℤ) (m : ℤ) :
    destination ⟨g,k+3*m⟩ = destination ⟨g,k⟩ := by
  unfold destination
  have e : ((g.gap.val : ℤ) + (k + 3*m)) % 3 = ((g.gap.val : ℤ) + k) % 3 := by omega
  simp [e]

theorem inverse_return (g : Port) (k : ℤ) :
    destination ⟨destination ⟨g,k⟩,-k⟩ = g := by
  rcases g with ⟨b, ⟨j,hj⟩⟩
  simp [destination]
  omega

def meet (a b : Option Port) : Bool :=
  match a,b with
  | some x,some y => decide (x = y)
  | _,_ => false

theorem meeting (a b : Option Port) : meet a b = true ↔ ∃ g, a = some g ∧ b = some g := by
  cases a <;> cases b <;> simp [meet,eq_comm]

theorem other_gap (a b : Port) (h : a.gap ≠ b.gap) :
    meet (some a) (some b) = false := by
  exact decide_eq_false (fun x => h (congrArg Port.gap x))

def launch (exchange incoming near : Bool) := near && (exchange || !incoming)

theorem select_excludes_meet (near : Bool) : launch false true near = false := by
  simp [launch]

theorem exchange_meets (incoming : Bool) : launch true incoming true = true := by
  simp [launch]

-- Call only on a qualified encounter. The opposite pole is also reversed if both.
def reverseAt (side both : Bool) (pole : Bool → Bool) (i : Bool) : Bool :=
  if both || decide (i = side) then !pole i else pole i

theorem instant (side both : Bool) (p : Bool → Bool) :
    reverseAt side both p side = !p side := by simp [reverseAt]

theorem local_other (side : Bool) (p : Bool → Bool) :
    reverseAt side false p (!side) = p (!side) := by cases side <;> simp [reverseAt]

theorem twice (side both : Bool) (p : Bool → Bool) :
    reverseAt side both (reverseAt side both p) = p := by
  funext i
  unfold reverseAt
  split <;> simp

def signed (k : ℤ) (positive : Bool) := if positive then k else -k

theorem handedness (k : ℤ) (side both : Bool) (p : Bool → Bool) :
    signed k (reverseAt side both p side) = - signed k (p side) := by
  rw [instant]
  cases p side <;> simp [signed]

-- One unit at emission. The four disjoint outcomes below remove a unit from flight.
structure Ledger where
  sent : ℕ
  flying : ℕ
  blocked : ℕ
  unknown : ℕ
  accepted : ℕ
  rejected : ℕ

def balanced (l : Ledger) := l.sent = l.flying+l.blocked+l.unknown+l.accepted+l.rejected

inductive Outcome | none | blocked | unknown | accepted | rejected

def post (l : Ledger) (emit : Bool) (o : Outcome) : Ledger :=
  {sent := l.sent+emit.toNat
   flying := l.flying + emit.toNat - (match o with | .none => 0 | _ => 1)
   blocked := l.blocked + (match o with | .blocked => 1 | _ => 0)
   unknown := l.unknown + (match o with | .unknown => 1 | _ => 0)
   accepted := l.accepted + (match o with | .accepted => 1 | _ => 0)
   rejected := l.rejected + (match o with | .rejected => 1 | _ => 0)}

theorem conservation (l : Ledger) (emit : Bool) (o : Outcome)
    (old : balanced l) (prior : o ≠ .none → 0 < l.flying) :
    balanced (post l emit o) := by
  cases o <;> simp [post, balanced] at * <;> omega

theorem exchange_load (l : Ledger) (o : Outcome) (h : o ≠ .none) :
    (post l true o).flying = l.flying := by
  cases o <;> simp_all [post]

/-- At 30° per window and a positive number m of ticks per window,
    transfer from one center to the other requires an odd window lag. -/
theorem transport_center (m j : ℕ) (hm : 0 < m) :
    ((m*j)/m) % 2 = 1 ↔ j % 2 = 1 := by
  rw [Nat.mul_div_cancel_left _ hm]

/- The measured default seed-24 calendar is a subset of these residues.
   The mathematical argument only needs that inclusion and a fixed delay. -/
def slot (upper : Bool) (t : ℕ) : Prop := t % 4 = if upper then 0 else 3
def reachable (upper : Bool) (t delay : ℕ) : Prop :=
  slot upper t ∧ slot (!upper) (t + delay)

theorem delay_class {u : Bool} {t d : ℕ} (h : reachable u t d) :
    d % 4 = if u then 3 else 1 := by
  cases u <;> simp [reachable, slot] at * <;> omega

theorem same_direction {u v : Bool} {t t' d : ℕ}
    (a : reachable u t d) (b : reachable v t' d) : u = v := by
  have h := (delay_class a).symm.trans (delay_class b)
  cases u <;> cases v <;> simp_all

/-- Each element records the original source end and launch time of a packet
    that met a departure. A local reversal affects its destination only. -/
def afterMeetings (p : Bool → Bool) (l : List (Bool × ℕ)) :=
  l.foldl (fun q e => reverseAt (!e.1) false q) p

theorem source_unchanged {u : Bool} {t d : ℕ} (a : reachable u t d)
    (l : List (Bool × ℕ)) (ok : ∀ e ∈ l, reachable e.1 e.2 d) (p : Bool → Bool) :
    afterMeetings p l u = p u := by
  induction l generalizing p with
  | nil => rfl
  | cons e es ih =>
    have he : e.1 = u := same_direction (ok e (by simp)) a
    have tail : ∀ b ∈ es, reachable b.1 b.2 d :=
      fun b h => ok b (List.mem_cons_of_mem _ h)
    change afterMeetings (reverseAt (!e.1) false p) es u = p u
    rw [ih tail, he]
    simp [reverseAt]

theorem local_route_unchanged {g : Port} {t d : ℕ} (a : reachable g.upper t d)
    (l : List (Bool × ℕ)) (ok : ∀ e ∈ l, reachable e.1 e.2 d) (p : Bool → Bool) (k : ℤ) :
    destination ⟨g, signed k (afterMeetings p l g.upper)⟩ =
    destination ⟨g, signed k (p g.upper)⟩ := by
  rw [source_unchanged a l ok p]

end TriOctagon.ReturnTraffic
