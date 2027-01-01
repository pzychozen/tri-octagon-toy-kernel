import SRGFourMarks
import Mathlib.Data.Nat.Prime.Infinite

/-! The interval from 3/50 through 1/16 in the closest-factor geometry.
All inequalities are stated by clearing the positive denominator. -/
namespace TriOctagon.VesicaTail
open SRGClosest
variable {k u v x y : ℕ}

def window (k u v : ℕ) : Prop :=
  3*(k+u+v) ≤ 50*(v-u) ∧ 16*(v-u) ≤ k+u+v

theorem bounds (f : u*v = k+1) (lt : u < v) (h : window k u v) :
    u ≤ 15 ∧ (u ≤ 14 → v ≤ 237 ∧ k ≤ 3317) ∧ (u = 15 → 396 ≤ v) := by
  obtain ⟨lo,hi⟩ := h
  refine ⟨?_,?_,?_⟩
  · by_contra! big
    have := Nat.mul_le_mul_right v (show 16 ≤ u by omega)
    omega
  · intro small
    have h1 := Nat.mul_le_mul_right v small
    omega
  · rintro rfl
    omega

theorem shorter (f : x*y = u*v) (hx : u < x) (hy : u < y) :
    x+y < u+v := by
  apply Nat.lt_of_mul_lt_mul_left (a := u)
  zify at f hx hy ⊢
  nlinarith only [f, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

theorem longer (hu : 0 < u) (lt : u ≤ v) (f : x*y = u*v) (hx : x ≤ u) :
    u+v ≤ x+y := by
  have hy : u ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hu
    exact le_trans (Nat.mul_le_mul_left u lt) (by rw [← f]; exact Nat.mul_le_mul_right y hx)
  apply Nat.le_of_mul_le_mul_left _ hu
  zify at f hx hy ⊢
  nlinarith only [f, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem closest_criterion (f : u*v = k+1) (lt : u ≤ v) :
    Closest k u v ↔ ∀ x y, x*y = u*v → x ≤ u ∨ y ≤ u := by
  have hu := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  constructor
  · intro c x y eq
    by_contra! h
    exact (shorter eq h.1 h.2).not_ge (c.2 x y (eq.trans f))
  · intro h
    refine ⟨f,?_⟩
    intro x y e
    have eq := e.trans f.symm
    rcases h x y eq with a|b
    · exact longer hu lt eq a
    · rw [Nat.add_comm x y]
      exact longer hu lt ((Nat.mul_comm y x).trans eq) b

theorem prime_closest (f : u*v = k+1) (lt : u ≤ v) (p : Nat.Prime v) :
    Closest k u v := by
  rw [closest_criterion f lt]
  intro x y eq
  have hp : v ∣ x*y := by rw [eq]; exact dvd_mul_left _ _
  rcases p.dvd_mul.mp hp with a | b
  · have hvx := Nat.le_of_dvd (Nat.pos_of_mul_pos_right (by omega : 0 < x*y)) a
    right
    apply Nat.le_of_mul_le_mul_right _ p.pos
    rw [← eq,Nat.mul_comm x y]
    exact Nat.mul_le_mul_left y hvx
  · have hvy := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (by omega : 0 < x*y)) b
    left
    apply Nat.le_of_mul_le_mul_right _ p.pos
    rw [← eq]
    exact Nat.mul_le_mul_left x hvy

/-- A composite large factor has a proper divisor greater than u. -/
theorem prime_iff (f : u*v = k+1) (large : u^2 < v) :
    Closest k u v ↔ Nat.Prime v := by
  have hu : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  have hlt : u < v := by nlinarith
  refine ⟨?_,prime_closest f hlt.le⟩
  intro c
  by_contra np
  obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ v)).mp np
  have ha' : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hb' : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  have crit := (closest_criterion f hlt.le).mp c
  have h₁ := crit (u*a) b (by rw [mul_assoc,e])
  have h₂ := crit (u*b) a (by rw [mul_assoc,mul_comm b a,e])
  have h₃ := Nat.mul_lt_mul_of_pos_left ha' hu
  have h₄ := Nat.mul_lt_mul_of_pos_left hb' hu
  have := Nat.mul_le_mul (show a ≤ u by omega) (show b ≤ u by omega)
  rw [sq] at large
  omega

theorem tail_prime (hv : 396 ≤ v) :
    Closest (15*v-1) 15 v ↔ Nat.Prime v :=
  prime_iff (by omega) (by omega)

theorem tail_strict (f : 15*v = k+1) (hv : 397 ≤ v) :
    3*(k+15+v) < 50*(v-15) ∧ 16*(v-15) < k+15+v := by omega

theorem tail_iff (hv : 396 ≤ v) :
    Closest (15*v-1) 15 v ∧ window (15*v-1) 15 v ↔ Nat.Prime v := by
  rw [tail_prime hv]
  unfold window
  exact and_iff_left (by omega)

theorem unbounded (n : ℕ) :
    ∃ k p, n < k ∧ 397 ≤ p ∧ Nat.Prime p ∧ Closest k 15 p ∧
      3*(k+15+p) < 50*(p-15) ∧ 16*(p-15) < k+15+p := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (n+397)
  exact ⟨15*p-1,p,by omega,by omega,hp,(tail_prime (by omega)).mpr hp,
    tail_strict (by omega) (by omega)⟩

set_option maxHeartbeats 2000000 in
theorem upper_candidates (f : u*v = k+1) (lt : u < v) (hi : 16*(v-u) = k+u+v) :
    (k = 1429 ∧ u = 13 ∧ v = 110) ∨ (k = 3317 ∧ u = 14 ∧ v = 237) := by
  have hu : u ≤ 14 := by
    by_contra! big
    have := Nat.mul_le_mul_right v (show 15 ≤ u by omega)
    omega
  interval_cases u <;> omega

theorem no_upper (c : Closest k u v) (lt : u < v) :
    16*(v-u) ≠ k+u+v := by
  intro h
  rcases upper_candidates c.1 lt h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have := c.2 26 55 (by decide)
    omega
  · have := c.2 42 79 (by decide)
    omega

theorem lower_iff (c : Closest k u v) (lt : u < v) :
    3*(k+u+v) = 50*(v-u) ↔ k = 309 := by
  rw [eq_comm]
  exact SRGFourMarks.unique_step c lt

def head : List (ℕ × ℕ) :=
  [(4,6), (6,11), (8,19), (10,31), (11,43), (12,59), (12,61), (12,67),
   (13,89), (13,91), (13,97), (13,101), (13,103), (13,107), (13,109),
   (14,149), (14,151), (14,157), (14,163), (14,167), (14,173), (14,179),
   (14,181), (14,191), (14,193), (14,197), (14,199), (14,211), (14,223),
   (14,227), (14,229), (14,233)]

theorem head_count : head.length = 32 ∧ head.Nodup := by decide +kernel

/-- Checking divisors through 57 is sufficient for the bounded part. -/
def test (u v : ℕ) : Prop :=
  ∀ x : Fin 58, u < x.val → x.val * x.val ≤ u*v → ¬ x.val ∣ u*v

theorem small_test (f : u*v = k+1) (lt : u < v) (b : k ≤ 3317) :
    Closest k u v ↔ test u v := by
  rw [closest_criterion f lt.le]
  constructor
  · rintro c x hx e ⟨y,t⟩
    have xy : x.val ≤ y := Nat.le_of_mul_le_mul_left (e.trans_eq t) (by omega)
    rcases c _ _ t.symm with h|h <;> omega
  · intro t
    have take (x y : ℕ) (e : x*y = u*v) (h : x ≤ y) : x ≤ u := by
      have p : x*x ≤ u*v := (Nat.mul_le_mul_left x h).trans_eq e
      have r : x < 58 := Nat.mul_self_lt_mul_self_iff.mp (by omega)
      by_contra! bad
      exact t ⟨x,r⟩ bad p ⟨y,e.symm⟩
    intro x y e
    rcases le_total x y with h|h
    · exact Or.inl (take x y e h)
    · exact Or.inr (take y x ((Nat.mul_comm y x).trans e) h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem enumerate :
    ∀ i : Fin 15, ∀ j : Fin 238,
    let a := i.val
    let b := j.val
    (0 < a ∧ a < b ∧
     3*(a*b-1+a+b) ≤ 50*(b-a) ∧ 16*(b-a) ≤ a*b-1+a+b ∧
     (∀ x : Fin 58, a < x.val → x.val * x.val ≤ a*b → ¬ x.val ∣ a*b)) ↔
    (a,b) ∈ head := by
  decide +kernel

theorem head_limits :
    ∀ p ∈ head, p.1 ≤ 14 ∧ p.2 ≤ 237 ∧ p.1 < p.2 ∧ 2 < p.1*p.2 ∧
      p.1*p.2 - 1 ≤ 3261 := by decide +kernel

def headSteps := head.map (fun p => p.1*p.2-1)

theorem steps_count :
    headSteps.length = 32 ∧ headSteps.Nodup ∧ 3261 ∈ headSteps := by decide +kernel

theorem head_iff (f : u*v = k+1) (lt : u < v) (su : u ≤ 14) (sv : v ≤ 237) :
    Closest k u v ∧ window k u v ↔ (u,v) ∈ head := by
  have hu := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  have b : k ≤ 3317 := by
    have := Nat.mul_le_mul su sv
    omega
  have e := enumerate ⟨u,by omega⟩ ⟨v,by omega⟩
  change (0 < u ∧ u < v ∧ 3*(u*v-1+u+v) ≤ 50*(v-u) ∧
    16*(v-u) ≤ u*v-1+u+v ∧ test u v) ↔ (u,v) ∈ head at e
  rw [show u*v-1 = k by omega] at e
  rw [small_test f lt b, ← e]
  unfold window
  exact ⟨fun h => ⟨hu,lt,h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩⟩

theorem classification (f : u*v = k+1) (lt : u < v) :
    Closest k u v ∧ window k u v ↔
    (u,v) ∈ head ∨ (u = 15 ∧ 397 ≤ v ∧ Nat.Prime v) := by
  constructor
  · rintro ⟨c,w⟩
    obtain ⟨top,small,big⟩ := bounds f lt w
    rcases lt_or_eq_of_le top with h|rfl
    · have s : u ≤ 14 := by omega
      exact Or.inl ((head_iff f lt s (small s).1).mp ⟨c,w⟩)
    · have hv := big rfl
      have p := (prime_iff f (by omega)).mp c
      have nv : v ≠ 396 := by
        intro bad
        rw [bad] at p
        exact Nat.not_prime_of_dvd_of_ne (by decide : 2 ∣ 396) (by decide) (by decide) p
      exact Or.inr ⟨rfl,by omega,p⟩
  · rintro (mem | ⟨rfl, hv, p⟩)
    · have e := head_limits (u,v) mem
      exact (head_iff f lt e.1 e.2.1).mpr mem
    · obtain ⟨a,b⟩ := tail_strict f hv
      exact ⟨prime_closest f lt.le p, a.le, b.le⟩

theorem steps (k : ℕ) :
    (∃ u v, u < v ∧ Closest k u v ∧ window k u v) ↔
    k ∈ headSteps ∨ (∃ p, 397 ≤ p ∧ Nat.Prime p ∧ k = 15*p-1) := by
  constructor
  · rintro ⟨u,v,lt,c,w⟩
    have f := c.1
    rcases (classification f lt).mp ⟨c,w⟩ with mem | ⟨rfl,h,p⟩
    · exact Or.inl (List.mem_map.mpr ⟨(u,v),mem,show u*v-1=k by omega⟩)
    · exact Or.inr ⟨v,h,p,by omega⟩
  · rintro (mem | ⟨p,h,hp,rfl⟩)
    · obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp mem
      change u*v-1=k at e
      have lt : u < v := (head_limits _ m).2.2.1
      have prod : 2 < u*v := (head_limits _ m).2.2.2.1
      exact ⟨u,v,lt,(classification (by omega : u*v=k+1) lt).mpr (Or.inl m)⟩
    · exact ⟨15,p,by omega,(tail_iff (by omega)).mpr hp⟩

#print axioms classification
#print axioms steps_count
#print axioms steps
#print axioms unbounded
#print axioms no_upper

def num (t : ℕ × ℕ) := t.2-t.1
def den (t : ℕ × ℕ) := t.1*t.2-1+t.1+t.2

def equalRatio (s t : ℕ × ℕ) := num s * den t = num t * den s

theorem equal_symm (s t : ℕ × ℕ) : equalRatio s t ↔ equalRatio t s := eq_comm

theorem head_distinct :
    ∀ s ∈ head, ∀ t ∈ head, num s * den t = num t * den s → s = t := by
  decide +kernel

theorem tail_distinct {p r : ℕ} (hp : 397 ≤ p) (hr : 397 ≤ r)
    (e : equalRatio (15,p) (15,r)) : p = r := by
  change (p-15)*(15*r-1+15+r) = (r-15)*(15*p-1+15+p) at e
  rw [show 15*r-1+15+r = 16*r+14 by omega,
      show 15*p-1+15+p = 16*p+14 by omega] at e
  zify [show 15 ≤ p by omega,show 15 ≤ r by omega] at e
  zify
  nlinarith only [e]

def coeff (s : ℕ × ℕ) := den s - 16*num s
def target (s : ℕ × ℕ) := 15*den s + 14*num s

theorem crosses :
    ∀ s ∈ head, 16*num s < den s ∧
      (coeff s ∣ target s →
        (s = (4,6) ∧ target s / coeff s = 523) ∨
        2 ∣ target s / coeff s ∨ 3 ∣ target s / coeff s) := by
  decide +kernel

theorem cross {s : ℕ × ℕ} {p : ℕ} (hs : s ∈ head)
    (hp : 397 ≤ p) (prime : Nat.Prime p) (e : equalRatio s (15,p)) :
    s = (4,6) ∧ p = 523 := by
  obtain ⟨lt,c⟩ := crosses s hs
  change num s * (15*p-1+15+p) = (p-15)*den s at e
  rw [show 15*p-1+15+p = 16*p+14 by omega] at e
  have eq : target s = coeff s * p := by
    unfold target coeff
    zify [lt.le,show 15 ≤ p by omega] at e ⊢
    nlinarith only [e]
  have hc : 0 < coeff s := Nat.sub_pos_of_lt lt
  have d := c ⟨p,eq⟩
  rw [eq,Nat.mul_div_cancel_left _ hc] at d
  rcases d with h|h|h
  · exact h
  · exact (Nat.not_prime_of_dvd_of_ne h (by decide) (by omega) prime).elim
  · exact (Nat.not_prime_of_dvd_of_ne h (by decide) (by omega) prime).elim

theorem only_duplicate {l : ℕ}
    (lt : u < v) (c : Closest k u v) (w : window k u v)
    (lt' : x < y) (c' : Closest l x y) (w' : window l x y) :
    (v-u)*(l+x+y) = (y-x)*(k+u+v) ↔
    (u,v) = (x,y) ∨ ((u,v) = (4,6) ∧ (x,y) = (15,523)) ∨
       ((x,y) = (4,6) ∧ (u,v) = (15,523)) := by
  have eq (a b n : ℕ) (f : a*b=n+1) : den (a,b) = n+a+b := by
    change a*b-1+a+b = n+a+b
    omega
  rw [← eq _ _ _ c.1, ← eq _ _ _ c'.1]
  change equalRatio (u,v) (x,y) ↔ _
  constructor
  · intro h
    rcases (classification c.1 lt).mp ⟨c,w⟩ with a|⟨rfl,b,p⟩ <;>
      rcases (classification c'.1 lt').mp ⟨c',w'⟩ with d|⟨rfl,e,q⟩
    · exact Or.inl (head_distinct _ a _ d h)
    · obtain ⟨r,rfl⟩ := cross a e q h
      exact Or.inr (Or.inl ⟨r,rfl⟩)
    · obtain ⟨r,rfl⟩ := cross d b p ((equal_symm _ _).mp h)
      exact Or.inr (Or.inr ⟨r,rfl⟩)
    · exact Or.inl (by rw [tail_distinct b e h])
  · rintro (h|⟨h,j⟩|⟨h,j⟩)
    · rw [h]; exact rfl
    · rw [h,j]; rfl
    · rw [h,j]; rfl

theorem duplicate :
    Closest 23 4 6 ∧ window 23 4 6 ∧ Closest 7844 15 523 ∧ window 7844 15 523 ∧
    33*(6-4:ℕ) = 2*(23+4+6) ∧ 33*(523-15:ℕ) = 2*(7844+15+523) := by
  have h := (classification (by decide : 4*6=23+1) (by decide)).mpr (Or.inl (by decide))
  have t := (tail_iff (by decide : 396 ≤ 523)).mpr (by decide +kernel)
  exact ⟨h.1,h.2,t.1,t.2,rfl,rfl⟩

#print axioms only_duplicate
#print axioms duplicate

end TriOctagon.VesicaTail
