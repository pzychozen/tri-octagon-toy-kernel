import TwoFamilies

/-! Arbitrary sequences of adjacent cancellations. Every complete reduction
has the same word, and its length determines the unsigned winding. -/
namespace TriOctagon.CancelTurns
open TwoFamilies

inductive Reduces : List Bool → List Bool → Prop
  | done (v) : Reduces v v
  | erase (p : List Bool) (e : Bool) (r w : List Bool) (tail : Reduces (p ++ r) w) :
      Reduces (p ++ e :: e :: r) w

def Stuck (w : List Bool) : Prop :=
  ∀ (p r : List Bool) (e : Bool), w ≠ p ++ e :: e :: r

theorem preserves {w v} (red : Reduces w v) (k : Int) : walk w k = walk v k := by
  induction red with
  | done => rfl
  | erase p e r v _ ih => rw [erase_same,ih]

theorem shrinks {w v} (red : Reduces w v) : v.length ≤ w.length := by
  induction red with
  | done => exact Nat.le_refl _
  | erase p e r v _ ih =>
    simp only [List.length_append,List.length_cons] at *
    omega

theorem prepend {w v} (red : Reduces w v) (a : Bool) : Reduces (a::w) (a::v) := by
  induction red with
  | done => exact .done _
  | erase p e r v _ ih => exact .erase (a::p) e r (a::v) ih

theorem chain {w v u} (first : Reduces w v) (next : Reduces v u) : Reduces w u := by
  induction first with
  | done => exact next
  | erase p e r v _ ih => exact .erase p e r u (ih next)

theorem alt_length (e : Bool) (n : Nat) : (alternating e n).length = n := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [alternating,List.length_cons,ih]

theorem no_more (e : Bool) (n : Nat) : Stuck (alternating e n) := by
  induction n generalizing e with
  | zero => simp [Stuck,alternating]
  | succ n ih =>
    intro p r a h
    cases p with
    | nil =>
      cases n with
      | zero => simp [alternating] at h
      | succ n => cases e <;> cases a <;> simp [alternating] at h
    | cons b p =>
      rw [alternating,List.cons_append,List.cons.injEq] at h
      exact ih (!e) p r a h.2

theorem terminal (w : List Bool) (h : Stuck w) :
    ∃ e n, w = alternating e n := by
  induction w with
  | nil => exact ⟨false,0,rfl⟩
  | cons a w ih =>
    have tail : Stuck w := fun p r e he => h (a::p) r e (congrArg (a :: ·) he)
    obtain ⟨b,n,rfl⟩ := ih tail
    cases n with
    | zero => exact ⟨a,1,rfl⟩
    | succ n =>
      have ne : a ≠ b := by
        rintro rfl
        exact h [] (alternating (!a) n) a rfl
      have f : b = !a := by cases a <;> cases b <;> simp_all
      exact ⟨a,n+2,by rw [f]; rfl⟩

theorem reaches (w : List Bool) : ∃ e n, Reduces w (alternating e n) := by
  induction w with
  | nil => exact ⟨false,0,.done []⟩
  | cons a w ih =>
    obtain ⟨b,n,r⟩ := ih
    have t := prepend r a
    cases n with
    | zero => exact ⟨a,1,t⟩
    | succ n =>
      by_cases ab : a=b
      · subst b
        exact ⟨!a,n,chain t (.erase [] a (alternating (!a) n) _ (.done _))⟩
      · have f : b = !a := by cases a <;> cases b <;> simp_all
        exact ⟨a,n+2,by rw [f] at t; exact t⟩

def normal (w : List Bool) := alternating (decide (walk w 0 < 0)) (walk w 0).natAbs

theorem identified {w v} (red : Reduces w v) (endp : Stuck v) : v = normal w := by
  obtain ⟨e,n,rfl⟩ := terminal v endp
  unfold normal
  rw [preserves red,straight]
  cases n with
  | zero => cases e <;> rfl
  | succ n =>
    have len : ((n:Int)+1).natAbs = n+1 := by omega
    have pos : ¬ ((n:Int)+1 < 0) := by omega
    cases e <;> simp [len,pos]

theorem existence (w : List Bool) : Reduces w (normal w) ∧ Stuck (normal w) := by
  obtain ⟨e,n,h⟩ := reaches w
  rw [← identified h (no_more e n)]
  exact ⟨h,no_more e n⟩

theorem unique {w v u} (rv : Reduces w v) (ru : Reduces w u) (sv : Stuck v) (su : Stuck u) :
    v = u := (identified rv sv).trans (identified ru su).symm

theorem length_closed {w v} (r : Reduces w v) (sv : Stuck v)
    {k n : Int} (cl : walk w k - k = 12*n) : v.length = 12*n.natAbs := by
  obtain ⟨e,m,rfl⟩ := terminal v sv
  rw [preserves r,straight] at cl
  rw [alt_length]
  split at cl <;> omega

/-- The alternating sum is a direct readout of sector displacement. -/
def contrast : List Bool → Int
  | [] => 0
  | e::w => (if e then -1 else 1) - contrast w

theorem displacement (w : List Bool) (k : Int) :
    walk w k = if k%2=0 then k+contrast w else k-contrast w := by
  induction w generalizing k with
  | nil => simp [contrast,walk]
  | cons e w ih =>
    change walk w (hop k e) = _
    rw [ih,contrast]
    cases e <;> simp [hop] <;> (repeat' split) <;> omega

theorem no_sign (w : List Bool) (k : Int) :
    (walk w k-k).natAbs = (contrast w).natAbs := by
  rw [displacement]
  split <;> omega

end TriOctagon.CancelTurns
