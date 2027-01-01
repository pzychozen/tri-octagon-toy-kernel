module

public import TriOctagon.SRGReopening

/-!
# The first three square steps with square diameter quotient

The divisor law works for arbitrary ordered factors of k+1. Only the
geometric interpretation needs the closest-pair condition. All the finite
exclusions use kernel reduction. The final statements link them to the
existing geometric and Euler predicates.
-/

@[expose] public section
namespace TriOctagon.SRGReopeningPairs

open TriOctagon.SRGClosest TriOctagon.SRGTransition TriOctagon.SRGReopening

theorem cancel_step (k b u v : Nat) (pos : 0<k)
    (e : k*k = b*b*((v-u)*k)) : k = b*b*(v-u) := by
  rw [← Nat.mul_assoc (b*b)] at e
  exact Nat.eq_of_mul_eq_mul_right pos e

theorem divisor_law (k b u v : Nat) (h : 1<u) (lt : u<v)
    (f : u*v=k+1) (eq : k=b*b*(v-u)) :
    u < b*b ∧ (b*b-u)*(v-u)=u*u-1 := by
  have step : u*(v-u)+u*u = k+1 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega),f]
  have large : 1 < u*u := by have := Nat.le_mul_self u; omega
  have bound := Nat.lt_of_mul_lt_mul_right
    (show u*(v-u)< b*b*(v-u) by omega)
  refine ⟨bound,?_⟩
  rw [Nat.sub_mul]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table17 : ∀ b : Fin 18, 17 < b.val*b.val →
    288 % (b.val*b.val-17) = 0 → b.val=5 ∨ b.val=7 := by decide +kernel

theorem only_seventeen (k b v : Nat) (lt : 17<v)
    (f : 17*v=k+1) (eq : k=b*b*(v-17)) :
    (k=441 ∧ b=7 ∧ v=26) ∨ (k=900 ∧ b=5 ∧ v=53) := by
  obtain ⟨a,c⟩ := divisor_law k b 17 v (by decide) lt f eq
  change (b*b-17)*(v-17)=288 at c
  have lim : b*b-17 ≤ 288 := by
    have := Nat.le_mul_of_pos_right (b*b-17) (show 0<v-17 by omega)
    omega
  have small : b < 18 := Nat.mul_self_lt_mul_self_iff.mp (by omega)
  have div : 288 % (b*b-17) = 0 := Nat.mod_eq_zero_of_dvd ⟨v-17,c.symm⟩
  have q : b=5 ∨ b=7 := table17 ⟨b,small⟩ a div
  rcases q with h|h <;> subst b <;> omega

-- At k=900 the only possible products with smaller factor at most 30
-- have smaller factor 1 or 17.
set_option maxRecDepth 10000 in
theorem factors901 : ∀ x : Fin 31, 901 % x.val = 0 → x.val=1 ∨ x.val=17 := by decide +kernel

theorem closest900 : Closest 900 17 53 := by
  have cut (x y : Nat) (e : x*y=901) (le : x≤y) : 70 ≤ x+y := by
    have limit : x<31 := Nat.mul_self_lt_mul_self_iff.mp (by
      have := Nat.mul_le_mul_left x le
      omega)
    have div : 901%x=0 := Nat.mod_eq_zero_of_dvd ⟨y,e.symm⟩
    have q : x=1 ∨ x=17 := factors901 ⟨x,limit⟩ div
    rcases q with h|h <;> subst x <;> omega
  refine ⟨by decide,?_⟩
  intro x y e
  by_cases h : x ≤ y
  · exact cut x y e h
  · rw [Nat.add_comm x y]
    exact cut y x (by rw [Nat.mul_comm]; exact e) (by omega)

theorem square900 : 900 = 30*30 ∧ Closest 900 17 53 ∧
    (53-17)*900 = 180*180 ∧ 900*900 = 5*5*((53-17)*900) :=
  ⟨rfl,closest900,by decide,by decide⟩

-- For each square check the smaller divisors first. Only there inspect b.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem small_table : ∀ m x : Fin 33,
    2≤m.val → 0<x.val → x.val≤m.val → (m.val*m.val+1)%x.val=0 →
    ∀ z : Fin 33, 1<z.val →
    m.val*m.val=z.val*z.val*((m.val*m.val+1)/x.val-x.val) →
    m.val=21 ∨ m.val=30 ∨ m.val=32 := by decide +kernel

theorem square_list (n u v b : Nat) (hn : 2 ≤ n) (lim : n ≤ 32)
    (lt : u<v) (f : u*v=n*n+1) (big : 1<b) (eq : n*n=b*b*(v-u)) :
    n=21 ∨ n=30 ∨ n=32 := by
  have pos : 0<u := by
    by_cases uz : u=0
    · rw [uz,Nat.zero_mul] at f; omega
    · omega
  have un : u≤n := Nat.mul_self_le_mul_self_iff.mp (by
    have := Nat.mul_lt_mul_of_pos_left lt pos
    omega)
  have bn : b≤n := Nat.mul_self_le_mul_self_iff.mp (by
    have := Nat.le_mul_of_pos_right (b*b) (show 0<v-u by omega)
    omega)
  have div : (n*n+1)%u=0 := Nat.mod_eq_zero_of_dvd ⟨v,f.symm⟩
  have v' : (n*n+1)/u=v := Nat.div_eq_of_eq_mul_right pos f.symm
  exact small_table ⟨n,by omega⟩ ⟨u,by omega⟩ hn pos un div ⟨b,by omega⟩ big (by
    change n*n=b*b*((n*n+1)/u-u)
    rw [v']; exact eq)


-- Independent finite divisor checks for the two other witnesses.
set_option maxRecDepth 10000 in
theorem close_small : (∀ x : Fin 22, 442 % x.val = 0 →
    43 ≤ x.val+442/x.val) ∧ (∀ x : Fin 33, 1025 % x.val = 0 →
    66 ≤ x.val+1025/x.val) := by decide +kernel

theorem certify_min (k u v n : Nat) (f : u*v=k+1)
    (bound : k+1<n*n)
    (tab : ∀ x : Fin n, (k+1)%x.val=0 → u+v ≤ x.val+(k+1)/x.val) :
    Closest k u v := by
  have cut (x y : Nat) (e : x*y=k+1) (le : x≤y) : u+v ≤ x+y := by
    have limit : x<n := Nat.mul_self_lt_mul_self_iff.mp (by
      have := Nat.mul_le_mul_left x le
      omega)
    have pos : 0<x := by
      by_cases z : x=0
      · rw [z,Nat.zero_mul] at e; omega
      · omega
    have div : (k+1)%x=0 := Nat.mod_eq_zero_of_dvd ⟨y,e.symm⟩
    have a : u+v ≤ x+(k+1)/x := tab ⟨x,limit⟩ div
    rw [Nat.div_eq_of_eq_mul_right pos e.symm] at a
    exact a
  refine ⟨f,?_⟩
  intro x y e
  by_cases h : x ≤ y
  · exact cut x y e h
  · rw [Nat.add_comm x y]
    exact cut y x (by rw [Nat.mul_comm]; exact e) (by omega)

theorem square441 : 441=21*21 ∧ Closest 441 17 26 ∧
    (26-17)*441=63*63 ∧ 441*441=7*7*((26-17)*441) :=
  ⟨rfl,certify_min 441 17 26 22 rfl (by decide) close_small.1,by decide,by decide⟩

theorem square1024 : 1024=32*32 ∧ Closest 1024 25 41 ∧
    (41-25)*1024=128*128 ∧ 1024*1024=8*8*((41-25)*1024) :=
  ⟨rfl,certify_min 1024 25 41 33 rfl (by decide) close_small.2,by decide,by decide⟩

theorem step_900 : Both 900 (firstSq 900 17 53) 4 ∧ SquareRatio 900 :=
  ⟨both_at (by decide) closest900 (by decide) (by decide),
   ⟨30,17,53,5,by decide,rfl,closest900,by decide,by decide,by decide⟩⟩

/-- The three witnesses and an exclusion of every other step in the interval. -/
theorem through_1024 (k : ℕ) (hk : k ≤ 1024) :
    SquareRatio k ↔ k = 441 ∨ k = 900 ∨ k = 1024 := by
  constructor
  · rintro ⟨n,u,v,b,hn,rfl,hc,lt,hb,hq⟩
    have q := (square_separation (by nlinarith : 0 < n^2) hq).1
    rw [sq n, sq b] at q
    rcases square_list n u v b hn (by nlinarith) lt (by rw [← sq]; exact hc.1) hb q
      with h | h | h <;> subst n <;> decide
  · rintro (rfl | rfl | rfl)
    · exact step_441.2.1
    · exact step_900.2
    · exact another_ratio

/-- With smaller factor u fixed, no search above u is needed for b. -/
theorem bounded_root (k b u v : ℕ) (hu : 1 < u) (lt : u < v)
    (f : u*v = k+1) (eq : k = b*b*(v-u)) : b ≤ u := by
  obtain ⟨_,c⟩ := divisor_law k b u v hu lt f eq
  have h := Nat.le_mul_of_pos_right (b*b-u) (show 0 < v-u by omega)
  by_contra! bad
  have g := Nat.mul_self_le_mul_self (show u+1 ≤ b by omega)
  have high : b*b ≤ u*u+u := by omega
  nlinarith only [high,g]

/-- Reconstruct a factor pair from a positive divisor of u²−1. -/
theorem divisor_converse (u b d : ℕ) (hu : 1 < u) (hb : u < b*b)
    (h : (b*b-u)*d = u*u-1) :
    u < u+d ∧ u*(u+d) = b*b*d+1 ∧
      (b*b*d)^2 = b^2*((u+d-u)*(b*b*d)) := by
  have hbig := Nat.le_mul_self u
  have hd : 0 < d := by
    by_contra! h0
    rw [show d=0 by omega,Nat.mul_zero] at h
    omega
  have hle : u*d ≤ b*b*d := Nat.mul_le_mul_right d hb.le
  rw [Nat.sub_mul] at h
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.mul_add]
    omega
  · rw [Nat.add_sub_cancel_left]
    ring

end TriOctagon.SRGReopeningPairs
