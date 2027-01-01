module

public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# Ordered product pairs in the Hilbert monoid of modulus eight

The product is the squared reading. Counting its possible first entries counts
ordered pairs, since a positive first entry determines the second uniquely.
The arithmetic admits every nonunit, including reducible entries.
-/

@[expose] public section
namespace TriOctagon.SRGHilbert

/-- Membership includes 1, also for the control modulus 1. -/
def Member (m y : ℕ) : Prop := ∃ j : ℕ, y = 1 + m * j

def Nonunit (m y : ℕ) : Prop := 1 < y ∧ Member m y

def Atom (m y : ℕ) : Prop :=
  Nonunit m y ∧ ∀ a b : ℕ, Nonunit m a → Nonunit m b → y ≠ a * b

theorem shifted (m x : ℕ) : Member m (x + 1) ↔ m ∣ x := by
  simp only [Member, dvd_def]
  exact exists_congr fun _ => by omega

theorem shift_product (x y : ℕ) : (x + 1) * (y + 1) = (x + y + x * y) + 1 := by
  ring

theorem member_eight (y : ℕ) : Member 8 y ↔ y % 8 = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    omega
  · intro h
    exact ⟨y / 8, by omega⟩

def D (a : ℕ) : Prop := 1 < a ∧ a % 8 = 1

theorem nonunit_eight (y : ℕ) : Nonunit 8 y ↔ D y := by
  simp only [Nonunit, D, member_eight]

/-- The two entries are ordered. -/
def Pair (Q a b : ℕ) : Prop := D a ∧ D b ∧ a * b = Q

def First (Q a : ℕ) : Prop := ∃ b, Pair Q a b

/-- Exactly three distinct first entries, presented in increasing order. -/
def Three (Q : ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < z ∧ ∀ a, First Q a ↔ a = x ∨ a = y ∨ a = z

variable {Q a b c d : ℕ}

theorem Pair.swap (h : Pair Q a b) : Pair Q b a :=
  ⟨h.2.1, h.1, by rw [Nat.mul_comm, h.2.2]⟩

theorem Pair.unique (h : Pair Q a b) (g : Pair Q a c) : b = c :=
  Nat.eq_of_mul_eq_mul_left (by have := h.1.1; omega) (h.2.2.trans g.2.2.symm)

theorem Pair.reverse (h : Pair Q a b) (g : Pair Q c d) (lt : a < c) : d < b := by
  by_contra! hn
  have h1 := Nat.mul_lt_mul_of_pos_right lt (show 0 < b by have := h.2.1.1; omega)
  have h2 := Nat.mul_le_mul_left c hn
  rw [h.2.2] at h1
  rw [g.2.2] at h2
  omega

/-- Complementation reverses the sorted order, so the middle pair is fixed. -/
theorem Three.center (t : Three Q) :
    ∃ x y z, x < y ∧ y < z ∧ Pair Q x z ∧ Pair Q y y ∧
      ∀ a, First Q a ↔ a = x ∨ a = y ∨ a = z := by
  obtain ⟨x,y,z,hxy,hyz,h⟩ := t
  obtain ⟨r,hr⟩ := (h x).2 (by simp)
  obtain ⟨s,hs⟩ := (h y).2 (by simp)
  obtain ⟨u,hu⟩ := (h z).2 (by simp)
  have hsr := hr.reverse hs hxy
  have hus := hs.reverse hu hyz
  have xr := (h r).1 ⟨x,hr.swap⟩
  have ys := (h s).1 ⟨y,hs.swap⟩
  have zu := (h u).1 ⟨z,hu.swap⟩
  have er : r = z := by omega
  have es : s = y := by omega
  exact ⟨x,y,z,hxy,hyz,er ▸ hr,es ▸ hs,h⟩

theorem Three.lower_bound (t : Three Q) : 33^2 ≤ Q := by
  obtain ⟨x,y,z,hxy,_,hx,hy,_⟩ := t.center
  have hy33 : 33 ≤ y := by
    have dx := hx.1
    have dy := hy.1
    have mul := hx.2.2.trans hy.2.2.symm
    unfold D at dx dy
    by_contra! hlt
    have he : y = 9 ∨ y = 17 ∨ y = 25 := by omega
    have fx : x = 9 ∨ x = 17 := by omega
    rcases he with rfl | rfl | rfl <;> rcases fx with rfl | rfl <;> omega
  rw [← hy.2.2, sq]
  exact Nat.mul_le_mul hy33 hy33

private theorem small_pair (h : Pair (33^2) a b) (ord : a ≤ b) :
    (a = 9 ∧ b = 121) ∨ (a = 33 ∧ b = 33) := by
  obtain ⟨⟨ha,ra⟩,_,eq⟩ := h
  have le : a ≤ 33 := by nlinarith
  have e : a = 9 ∨ a = 17 ∨ a = 25 ∨ a = 33 := by omega
  rcases e with rfl | rfl | rfl | rfl <;> omega

theorem pairs_at_33 : Pair (33^2) a b ↔
    (a = 9 ∧ b = 121) ∨ (a = 33 ∧ b = 33) ∨ (a = 121 ∧ b = 9) := by
  constructor
  · intro h
    rcases Nat.le_total a b with hab | hba
    · have := small_pair h hab
      omega
    · have := small_pair h.swap hba
      omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [Pair,D]

theorem first_triple : Three (33^2) := by
  refine ⟨9,33,121,by decide,by decide,fun a => ?_⟩
  simp only [First,pairs_at_33]
  constructor
  · rintro ⟨b,h⟩
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨121,by decide⟩
    · exact ⟨33,by decide⟩
    · exact ⟨9,by decide⟩

theorem atoms_at_33 (h : a = 9 ∨ a = 33 ∨ a = 121) : Atom 8 a := by
  simp only [Atom, nonunit_eight, D]
  refine ⟨by omega, ?_⟩
  rintro x y ⟨hx,mx⟩ ⟨hy,my⟩ eq
  have x9 : 9 ≤ x := by omega
  have y9 : 9 ≤ y := by omega
  have xle := Nat.mul_le_mul_left x y9
  have yle := Nat.mul_le_mul_right y x9
  have xeq : x = 9 := by omega
  have yeq : y = 9 := by omega
  subst x y
  omega

/-! ### The complete classification -/

/-- The three families of integer heights. -/
def Family (h : ℕ) : Prop :=
  (∃ p, Nat.Prime p ∧ p % 8 = 1 ∧ h = p^2) ∨
  (∃ p, Nat.Prime p ∧ p % 2 = 1 ∧ p % 8 ≠ 1 ∧ h = p^4) ∨
  (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
    p % 8 = q % 8 ∧ p % 8 ≠ 1 ∧ h = p*q)

private theorem Three.exhaust (t : Three Q) (ha : First Q a) (hb : First Q b)
    (hc : First Q c) (hd : First Q d) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    d = a ∨ d = b ∨ d = c := by
  obtain ⟨x,y,z,_,_,e⟩ := t
  rw [e] at ha hb hc hd
  omega

private theorem one_mul_mod {m n : ℕ} (hm : m % 8 = 1) : (m * n) % 8 = n % 8 := by
  rw [Nat.mul_mod, hm, one_mul, Nat.mod_mod]

private theorem odd_square {m : ℕ} (hm : m % 2 = 1) : m^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h]

private theorem odd_divisor {h : ℕ} (hh : D h) (dvd : a ∣ h) : a % 2 = 1 := by
  by_contra! ne
  have da : 2 ∣ a := by omega
  have dh := da.trans dvd
  have := hh.2
  omega

theorem first_iff_dvd (hQ : Q % 8 = 1) :
    First Q a ↔ D a ∧ a < Q ∧ a ∣ Q := by
  constructor
  · rintro ⟨b,da,db,rfl⟩
    exact ⟨da, by nlinarith [da.1, db.1], dvd_mul_right _ _⟩
  · rintro ⟨da,lt,⟨b,rfl⟩⟩
    rw [one_mul_mod da.2] at hQ
    exact ⟨b,da,⟨by nlinarith, hQ⟩, rfl⟩

private theorem square_first {h : ℕ} (hh : D h) (ha : 1 < a) (lt : a < h)
    (dvd : a ∣ h) : First (h^2) (a^2) :=
  (first_iff_dvd (odd_square (by have := hh.2; omega))).2
    ⟨⟨by nlinarith,odd_square (odd_divisor hh dvd)⟩, by nlinarith, pow_dvd_pow_of_dvd dvd 2⟩

private theorem diagonal {h : ℕ} (hh : D h) : First (h^2) h :=
  ⟨h,hh,hh,by rw [sq]⟩

private theorem even_or_one {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    p^k % 8 = 1 ↔ p % 8 = 1 ∨ k % 2 = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    rw [pow_add, Nat.mul_comm, one_mul_mod (odd_square hp), ih]
    omega

private theorem pow_first {p n : ℕ} (hp : Nat.Prime p) (po : p % 2 = 1) :
    First (p^(2*n)) a ↔
      ∃ k, 0 < k ∧ k < 2*n ∧ (p % 8 = 1 ∨ k % 2 = 0) ∧ a = p^k := by
  have hQ : p^(2*n) % 8 = 1 := (even_or_one po _).2 (Or.inr (by omega))
  rw [first_iff_dvd hQ]
  constructor
  · rintro ⟨da,lt,dvd⟩
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).1 dvd
    refine ⟨k,?_, (Nat.pow_lt_pow_iff_right hp.one_lt).1 lt, (even_or_one po _).1 da.2,rfl⟩
    by_contra! hk
    have he : k = 0 := by omega
    simpa [he] using da.1
  · rintro ⟨k,hk,lt,r,rfl⟩
    refine ⟨⟨?_,(even_or_one po k).2 r⟩,
      Nat.pow_lt_pow_right hp.one_lt lt, Nat.pow_dvd_pow p lt.le⟩
    simpa using Nat.pow_lt_pow_right hp.one_lt hk

private theorem prime_power_test {p n : ℕ} (hp : Nat.Prime p) (po : p % 2 = 1) :
    Three (p^(2*n)) ↔ (p % 8 = 1 ∧ n = 2) ∨ (p % 8 ≠ 1 ∧ n = 4) := by
  have lt := @Nat.pow_lt_pow_iff_right p
  constructor
  · intro t
    obtain ⟨x,y,z,hxy,hyz,e⟩ := t
    obtain ⟨i,hi,_,ri,rfl⟩ := (pow_first hp po).1 ((e x).2 (by simp))
    obtain ⟨j,_,_,rj,rfl⟩ := (pow_first hp po).1 ((e y).2 (by simp))
    obtain ⟨k,_,hk,rk,rfl⟩ := (pow_first hp po).1 ((e z).2 (by simp))
    have ij := (lt hp.one_lt).1 hxy
    have jk := (lt hp.one_lt).1 hyz
    -- The first four multiples of an allowed step cannot all occur.
    have bound (u : ℕ) (pos : 0 < u) (par : p % 8 = 1 ∨ u % 2 = 0) : 2*n ≤ 4*u := by
      by_contra! h4
      have three : Three (p^(2*n)) := ⟨_,_,_,hxy,hyz,e⟩
      have a12 := Nat.pow_lt_pow_right hp.one_lt (show u < 2*u by omega)
      have a23 := Nat.pow_lt_pow_right hp.one_lt (show 2*u < 3*u by omega)
      have a34 := Nat.pow_lt_pow_right hp.one_lt (show 3*u < 4*u by omega)
      have := three.exhaust
        ((pow_first hp po).2 ⟨u,pos,by omega,par,rfl⟩)
        ((pow_first hp po).2 ⟨2*u,by omega,by omega,by omega,rfl⟩)
        ((pow_first hp po).2 ⟨3*u,by omega,by omega,by omega,rfl⟩)
        ((pow_first hp po).2 ⟨4*u,by omega,h4,by omega,rfl⟩)
        a12.ne (a12.trans a23).ne a23.ne
      omega
    by_cases h : p % 8 = 1
    · have := bound 1 (by decide) (Or.inl h)
      omega
    · have := bound 2 (by decide) (Or.inr rfl)
      have i2 : 2 ≤ i := by omega
      have j4 : 4 ≤ j := by omega
      have k6 : 6 ≤ k := by omega
      omega
  · rintro (⟨hp8,rfl⟩ | ⟨hp8,rfl⟩)
    · refine ⟨p^1,p^2,p^3,Nat.pow_lt_pow_right hp.one_lt (by decide),
        Nat.pow_lt_pow_right hp.one_lt (by decide),fun x => ?_⟩
      rw [pow_first hp po]
      constructor
      · rintro ⟨k,hk,lt,_,rfl⟩
        interval_cases k <;> simp
      · rintro (rfl|rfl|rfl)
        · exact ⟨1,by decide,by decide,Or.inl hp8,rfl⟩
        · exact ⟨2,by decide,by decide,Or.inl hp8,rfl⟩
        · exact ⟨3,by decide,by decide,Or.inl hp8,rfl⟩
    · refine ⟨p^2,p^4,p^6,Nat.pow_lt_pow_right hp.one_lt (by decide),
        Nat.pow_lt_pow_right hp.one_lt (by decide),fun x => ?_⟩
      rw [pow_first hp po]
      constructor
      · rintro ⟨k,hk,lt,r,rfl⟩
        have : k = 2 ∨ k = 4 ∨ k = 6 := by omega
        rcases this with rfl|rfl|rfl <;> simp
      · rintro (rfl|rfl|rfl)
        · exact ⟨2,by decide,by decide,Or.inr rfl,rfl⟩
        · exact ⟨4,by decide,by decide,Or.inr rfl,rfl⟩
        · exact ⟨6,by decide,by decide,Or.inr rfl,rfl⟩

private theorem different_primes {p q h : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lt : p < q) (pp : p ∣ h) (qq : q ∣ h) (dh : D h) (t : Three (h^2)) :
    p % 8 = q % 8 ∧ p % 8 ≠ 1 ∧ h = p*q := by
  have pn := hp.one_lt
  have qn := hq.one_lt
  have cop := hp.coprime_iff_not_dvd.2 (by rw [Nat.prime_dvd_prime_iff_eq hp hq]; omega)
  obtain ⟨u,hu⟩ := cop.mul_dvd_of_dvd_of_dvd pp qq
  have up : 0 < u := by
    by_contra! h0
    have : u = 0 := by omega
    rw [this,mul_zero] at hu
    have := dh.1
    omega
  have less : p*q ≤ h := by rw [hu]; exact Nat.le_mul_of_pos_right _ up
  have qh : q < h := by nlinarith
  have ph : p < h := lt.trans qh
  have pa := square_first dh pn ph pp
  have qa := square_first dh qn qh qq
  have ppq : p^2 < h := by nlinarith
  have pq : p^2 < q^2 := by nlinarith
  have ne : h ≠ q^2 := by
    intro he
    rw [he] at pp
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow pp))
  have only {r : ℕ} (hr : First (h^2) r) : r = p^2 ∨ r = h ∨ r = q^2 :=
    t.exhaust pa (diagonal dh) qa hr ppq.ne pq.ne ne
  have prodEq : h = p*q := by
    have u1 : u = 1 := by
      by_contra! hne
      have u2 : 1 < u := by omega
      have extra : q < q*u := by nlinarith
      have fac : h = p*(q*u) := by rw [hu,mul_assoc]
      have small : q*u < h := by rw [fac]; nlinarith
      have hg := only (square_first dh (qn.trans extra) small
        (show q*u ∣ h by rw [fac]; exact dvd_mul_left _ _))
      have hsq : q^2 < (q*u)^2 := by nlinarith
      have large : h < (q*u)^2 := by rw [fac]; nlinarith
      omega
    simpa [u1] using hu
  have pe : p % 8 ≠ 1 := by
    intro peq
    have hg := only ((first_iff_dvd (odd_square (by have := dh.2; omega))).2
      ⟨⟨pn,peq⟩,by nlinarith, dvd_pow pp (by decide : 2 ≠ 0)⟩)
    have les : p < p^2 := by nlinarith
    omega
  have mod : p % 8 = q % 8 := by
    have hm : (p*q) % 8 = 1 := prodEq ▸ dh.2
    have h1 : ((p*q)*p) % 8 = p % 8 := one_mul_mod hm
    rw [show p*q*p = p^2*q by ring, one_mul_mod (odd_square (odd_divisor dh pp))] at h1
    exact h1.symm
  exact ⟨mod,pe,prodEq⟩

private theorem triple_pq {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (lt : p < q)
    (same : p % 8 = q % 8) (off : p % 8 ≠ 1) : Three ((p*q)^2) := by
  have pn := hp.one_lt
  have qn := hq.one_lt
  have qo : q % 2 = 1 := by have := hq.odd_of_ne_two (by omega); exact Nat.odd_iff.mp this
  have po : p % 2 = 1 := by omega
  have mr : (p*q) % 8 = 1 := by
    rw [Nat.mul_mod,same,← Nat.mul_mod,← sq,odd_square qo]
  have dh : D (p*q) := ⟨by nlinarith,mr⟩
  refine ⟨p^2,p*q,q^2,by nlinarith,by nlinarith,fun r => ?_⟩
  constructor
  · intro hr
    have hQ := odd_square (show (p*q)%2 = 1 by omega)
    obtain ⟨⟨dr,rr⟩,rh,rd⟩ := (first_iff_dvd hQ).1 hr
    rw [mul_pow] at rd rh
    obtain ⟨a,b,ap,bq,rfl⟩ := Nat.dvd_mul.1 rd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).1 ap
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).1 bq
    have neq : q % 8 ≠ 1 := by omega
    have mixed : (p*q^2) % 8 = p % 8 := by rw [mul_comm,one_mul_mod (odd_square qo)]
    have mix : (p^2*q) % 8 = q % 8 := one_mul_mod (odd_square po)
    interval_cases i <;> interval_cases j <;>
      simp [mixed,mix,off,neq] at dr rr rh ⊢
  · rintro (rfl | rfl | rfl)
    · exact square_first dh pn (by nlinarith) (dvd_mul_right _ _)
    · exact diagonal dh
    · exact square_first dh qn (by nlinarith) (dvd_mul_left _ _)

/-- A unique prime divisor gives the two power cases. Two different prime
divisors force their product, with no additional factor. -/
theorem three_iff_family : Three Q ↔ ∃ h : ℕ, Family h ∧ Q = h^2 := by
  constructor
  · intro t
    obtain ⟨_,h,_,_,_,_,hh,_⟩ := t.center
    have e : Q = h^2 := by rw [sq,hh.2.2]
    have dh := hh.1
    have th : Three (h^2) := e ▸ t
    refine ⟨h,?_,e⟩
    obtain ⟨p,hp,pp⟩ := Nat.exists_prime_and_dvd (ne_of_gt dh.1)
    by_cases uniq : ∀ {d}, Nat.Prime d → d ∣ h → d = p
    · have pow := Nat.eq_prime_pow_of_unique_prime_dvd (by have := dh.1; omega) uniq
      have po := odd_divisor dh pp
      rw [pow, ← pow_mul, Nat.mul_comm] at th
      rcases (prime_power_test hp po).1 th with ⟨r,n⟩ | ⟨r,n⟩
      · exact Or.inl ⟨p,hp,r,by rw [pow,n]⟩
      · exact Or.inr (Or.inl ⟨p,hp,po,r,by rw [pow,n]⟩)
    · push Not at uniq
      obtain ⟨q,hq,qq,ne⟩ := uniq
      right
      right
      rcases lt_or_gt_of_ne ne with lt | lt
      · exact ⟨q,p,hq,hp,lt,different_primes hq hp lt qq pp dh th⟩
      · exact ⟨p,q,hp,hq,lt,different_primes hp hq lt pp qq dh th⟩
  · rintro ⟨h,f,rfl⟩
    rcases f with ⟨p,hp,r,rfl⟩ | ⟨p,hp,po,r,rfl⟩ | ⟨p,q,hp,hq,lt,same,off,rfl⟩
    · rw [← pow_mul]
      exact (prime_power_test hp (by omega)).2 (Or.inl ⟨r,rfl⟩)
    · rw [← pow_mul, Nat.mul_comm]
      exact (prime_power_test hp po).2 (Or.inr ⟨r,rfl⟩)
    · exact triple_pq hp hq lt same off

def orderedPairs (Q : ℕ) : Set (ℕ × ℕ) := {p | Pair Q p.1 p.2}

theorem count_three_iff : (orderedPairs Q).ncard = 3 ↔ Three Q := by
  have inj : Set.InjOn Prod.fst (orderedPairs Q) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ g eq
    change a = c at eq
    subst c
    exact Prod.ext rfl (Pair.unique h g)
  have im : Prod.fst '' orderedPairs Q = {a | First Q a} := by
    ext a
    constructor
    · rintro ⟨⟨i,j⟩,h,rfl⟩
      exact ⟨j,h⟩
    · rintro ⟨b,h⟩
      exact ⟨(a,b),h,rfl⟩
  rw [← inj.ncard_image,im,Set.ncard_eq_three]
  constructor
  · rintro ⟨x,y,z,nxy,nxz,nyz,e⟩
    have h (a : ℕ) : First Q a ↔ a = x ∨ a = y ∨ a = z := by
      change a ∈ {b | First Q b} ↔ _
      rw [e]
      simp
    have tr : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
        (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
    rcases tr with h₁|h₁|h₁|h₁|h₁|h₁
    all_goals
      refine ⟨_,_,_,h₁.1,h₁.2,fun a => ?_⟩
      rw [h]
    all_goals omega
  · rintro ⟨x,y,z,hxy,hyz,e⟩
    refine ⟨x,y,z,hxy.ne,(hxy.trans hyz).ne,hyz.ne,?_⟩
    ext a
    simp [e]

/-- A real target is allowed, including a nonintegral square root. -/
def atHeight (h : ℝ) : Set (ℕ × ℕ) :=
  {p | D p.1 ∧ D p.2 ∧ Real.sqrt (↑(p.1 * p.2 : ℕ)) = h}

private theorem sqrt_fiber (Q : ℕ) : atHeight (Real.sqrt (Q : ℝ)) = orderedPairs Q := by
  ext p
  simp only [atHeight,orderedPairs,Pair,Set.mem_ofPred_eq]
  rw [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_inj]

private theorem height_nat (n : ℕ) : atHeight (n : ℝ) = orderedPairs (n^2) := by
  rw [← sqrt_fiber, Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Complete classification, including the necessity that the height be integral. -/
theorem count_at_height (h : ℝ) :
    (atHeight h).ncard = 3 ↔ ∃ n : ℕ, Family n ∧ h = n := by
  constructor
  · intro c
    have ne : (atHeight h).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨⟨a,b⟩,_,_,eq⟩ := ne
    change Real.sqrt (↑(a*b : ℕ)) = h at eq
    rw [← eq, sqrt_fiber,count_three_iff,three_iff_family] at c
    obtain ⟨n,fn,e⟩ := c
    exact ⟨n,fn,by rw [← eq,e,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]⟩
  · rintro ⟨n,fn,rfl⟩
    rw [height_nat,count_three_iff,three_iff_family]
    exact ⟨n,fn,rfl⟩

theorem height_33_is_least : IsLeast {h : ℝ | (atHeight h).ncard = 3} 33 := by
  constructor
  · change (atHeight (↑(33 : ℕ))).ncard = 3
    rw [height_nat,count_three_iff]
    exact first_triple
  · intro h hc
    change (atHeight h).ncard = 3 at hc
    obtain ⟨n,_,rfl⟩ := (count_at_height h).1 hc
    rw [height_nat,count_three_iff] at hc
    have hn : 33 ≤ n := by nlinarith [hc.lower_bound]
    exact_mod_cast hn

/-! ### Atom filtering on the classified triples -/

private theorem atom_of_two_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (off : p % 8 ≠ 1) (neq : q % 8 ≠ 1) (h : D (p*q)) : Atom 8 (p*q) := by
  refine ⟨(nonunit_eight _).2 h,?_⟩
  intro x y hx hy eq
  obtain ⟨xl,xm⟩ := (nonunit_eight _).1 hx
  have yl := ((nonunit_eight _).1 hy).1
  have lt : x < p*q := by rw [eq]; nlinarith
  obtain ⟨i,j,di,dj,e⟩ := Nat.dvd_mul.1 (show x ∣ p*q from ⟨y,eq⟩)
  rcases (Nat.dvd_prime hp).1 di with rfl|rfl <;>
    rcases (Nat.dvd_prime hq).1 dj with rfl|rfl <;> subst x <;> simp at xl xm lt <;> omega

/-- On a fixed three-pair fiber, the diagonal being atomic is necessary
and sufficient for every entry to be atomic. -/
theorem atomic_triple {h : ℕ} (f : Family h) :
    (∀ a b, Pair (h^2) a b → Atom 8 a ∧ Atom 8 b) ↔ Atom 8 h := by
  have t := (three_iff_family (Q := h^2)).2 ⟨h,f,rfl⟩
  obtain ⟨_,m,_,_,_,_,diag,_⟩ := t.center
  have me : m = h := by nlinarith [diag.2.2]
  subst m
  constructor
  · exact fun oh => (oh h h diag).1
  · intro ah
    rcases f with ⟨p,hp,r,rfl⟩ | ⟨p,hp,po,_,rfl⟩ | ⟨p,q,hp,hq,lt,same,off,rfl⟩
    · have pn := (nonunit_eight p).2 ⟨hp.one_lt,r⟩
      exact (ah.2 p p pn pn (sq p)).elim
    · have pn := (nonunit_eight (p^2)).2 ⟨by nlinarith [hp.one_lt],odd_square po⟩
      exact (ah.2 (p^2) (p^2) pn pn (by ring)).elim
    · have dh := diag.1
      have pn := hp.one_lt
      have qn := hq.one_lt
      have pa := square_first dh pn (by nlinarith) (dvd_mul_right _ _)
      have qa := square_first dh qn (by nlinarith) (dvd_mul_left _ _)
      have one {a b : ℕ} (g : Pair ((p*q)^2) a b) : Atom 8 a := by
        have e := t.exhaust pa (diagonal dh) qa ⟨b,g⟩ (by nlinarith) (by nlinarith)
          (by nlinarith)
        rcases e with rfl|rfl|rfl
        · rw [sq]
          exact atom_of_two_primes hp hp off off (by rw [← sq]; exact g.1)
        · exact ah
        · rw [sq]
          exact atom_of_two_primes hq hq (by omega) (by omega) (by rw [← sq]; exact g.1)
      exact fun _ _ g => ⟨one g,one g.swap⟩

/-- Every nonunit has a finite atom factorization in its own Hilbert monoid. -/
theorem atomicity (m x : ℕ) (hx : Nonunit m x) :
    ∃ xs : List ℕ, xs.prod = x ∧ ∀ a ∈ xs, Atom m a := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases ha : Atom m x
    · exact ⟨[x],by simp [ha]⟩
    have split : ∃ a b, Nonunit m a ∧ Nonunit m b ∧ x = a*b := by
      by_contra! hn
      exact ha ⟨hx,hn⟩
    obtain ⟨a,b,pa,pb,e⟩ := split
    have ap := pa.1
    have bp := pb.1
    obtain ⟨as,aprod,aa⟩ := ih a (by nlinarith) pa
    obtain ⟨bs,bprod,ba⟩ := ih b (by nlinarith) pb
    refine ⟨as ++ bs,by rw [List.prod_append,aprod,bprod,e],?_⟩
    intro y hy
    exact (List.mem_append.1 hy).elim (aa y) (ba y)

/-! ### The moving Hilbert modulus and the fixed two-step comparison -/

theorem member_mul {m x y : ℕ} (hx : Member m x) (hy : Member m y) : Member m (x*y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j+m*i*j,by ring⟩

theorem member_of_dvd {m n y : ℕ} (div : m ∣ n) (hy : Member n y) : Member m y := by
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨k,rfl⟩ := div
  exact ⟨k*j,by rw [mul_assoc]⟩

theorem atom_persists {m n y : ℕ} (div : m ∣ n) (atom : Atom m y)
    (still : Member n y) : Atom n y :=
  ⟨⟨atom.1.1,still⟩,fun a b ha hb => atom.2 a b
    ⟨ha.1,member_of_dvd div ha.2⟩ ⟨hb.1,member_of_dvd div hb.2⟩⟩

theorem shifted_33 (m : ℕ) : Member m 33 ↔ m ∣ 32 := shifted m 32

theorem outside_power_three (n : ℕ) : ¬ Member (3^(n+1)) 33 := by
  intro h
  have d : 3 ∣ 32 := (dvd_pow_self 3 (by omega : n + 1 ≠ 0)).trans ((shifted_33 _).1 h)
  omega

theorem moving_shift (k n x : ℕ) : Member (k^(n+1)) (x+1) ↔ k^(n+1) ∣ x := shifted _ _

theorem nonunit_bound {m y : ℕ} (h : Nonunit m y) : m + 1 ≤ y := by
  obtain ⟨gt,j,rfl⟩ := h
  have pos : 0 < j := by
    by_contra! hj
    rw [show j = 0 by omega,mul_zero] at gt
    omega
  have := Nat.le_mul_of_pos_right m pos
  omega

theorem atom_below_square {m y : ℕ} (h : Nonunit m y) (lt : y < (m+1)^2) : Atom m y :=
  ⟨h,fun _ _ ha hb => ne_of_lt (lt.trans_le (by
    rw [sq]
    exact Nat.mul_le_mul (nonunit_bound ha) (nonunit_bound hb)))⟩

/-- The same shifted input can lose its old factorization before leaving
the Hilbert monoid altogether. -/
theorem shifted_27 :
    Nonunit 3 28 ∧ ¬ Atom 3 28 ∧ Atom 9 28 ∧ Atom 27 28 ∧ ¬ Member 81 28 := by
  have h9 : Nonunit 9 28 := ⟨by decide,⟨3,rfl⟩⟩
  have h27 : Nonunit 27 28 := ⟨by decide,⟨1,rfl⟩⟩
  refine ⟨⟨by decide,⟨9,rfl⟩⟩,?_,atom_below_square h9 (by decide),
    atom_below_square h27 (by decide),?_⟩
  · exact fun h => h.2 4 7 ⟨by decide,⟨1,rfl⟩⟩ ⟨by decide,⟨2,rfl⟩⟩ rfl
  · exact fun h => (by decide : ¬81 ∣ 27) ((shifted 81 27).1 h)

/-- The largest modulus is forced only after imposing a two-step repeat
starting at level zero. The equality is stated by divisibility. -/
theorem two_step (k m : ℕ) :
    (∀ n : ℕ, m ∣ k^(n+3) - k^(n+1)) ↔ m ∣ k^3-k := by
  constructor
  · intro h
    simpa using h 0
  · intro h n
    rw [pow_add,pow_add,pow_one,← Nat.mul_sub]
    exact dvd_mul_of_dvd_right h _

/-! ### Factorization lengths in the separate singular monoid -/

/-- Nonunit part of M(9,24), omitting the adjoined identity. -/
def M (x : ℕ) : Prop := x % 24 = 9

theorem M_iff (x : ℕ) : M x ↔ 3 ∣ x ∧ Member 8 x := by
  rw [M,member_eight]
  omega

theorem M_mul (ha : M a) (hb : M b) : M (a*b) := by
  unfold M at *
  rw [Nat.mul_mod,ha,hb]

def MAtom (x : ℕ) : Prop := M x ∧ ∀ y z, M y → M z → x ≠ y*z

def Length (x L : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.prod = x ∧ xs.length = L ∧ ∀ a ∈ xs, MAtom a

private theorem no_three_pow (n : ℕ) : ¬ 3 ∣ 11^n :=
  fun h => (by decide : ¬ 3 ∣ 11) (Nat.prime_three.dvd_of_dvd_pow h)

theorem supported_member (a b : ℕ) :
    M (3^a * 11^b) ↔ 0 < a ∧ (a+b) % 2 = 0 := by
  rw [M_iff,member_eight,Nat.prime_three.dvd_mul,or_iff_left (no_three_pow _)]
  have p : 3 ∣ 3^a ↔ 0 < a := by
    cases a with
    | zero => decide
    | succ k => exact iff_of_true (dvd_pow_self 3 (by omega)) (Nat.succ_pos _)
  have m : (3^a * 11^b) % 8 = 3^(a+b) % 8 := by
    rw [pow_add, Nat.mul_mod, Nat.mul_mod (3^a) (3^b), Nat.pow_mod 11 b 8, Nat.pow_mod 3 b 8]
  rw [m,p,even_or_one (by decide : 3 % 2 = 1),or_iff_right (by decide : 3 % 8 ≠ 1)]

theorem atom_nine : MAtom 9 := by
  refine ⟨by unfold M; decide,?_⟩
  intro y z hy hz
  unfold M at hy hz
  have yl : 9 ≤ y := by omega
  have zl : 9 ≤ z := by omega
  nlinarith

theorem atom_single_three (q : ℕ) : MAtom (3*11^(2*q+1)) := by
  refine ⟨?_,?_⟩
  · simpa using (supported_member 1 (2*q+1)).2 ⟨by decide,by omega⟩
  · intro y z hy hz he
    have dd := Nat.mul_dvd_mul ((M_iff _).1 hy).1 ((M_iff _).1 hz).1
    rw [← he, Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at dd
    exact no_three_pow _ dd

theorem supported_atom (a b : ℕ) : MAtom (3^a * 11^b) ↔
    (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b % 2 = 1) := by
  constructor
  · intro h
    obtain ⟨pos,par⟩ := (supported_member _ _).1 h.1
    by_cases a1 : a = 1
    · omega
    by_cases b0 : b = 0
    · by_contra! no
      have le : 3 ≤ a := by omega
      apply h.2 9 (3^(a-2)*11^0) atom_nine.1 ((supported_member _ _).2 ⟨by omega,by omega⟩)
      rw [b0,← mul_assoc,show 9 = 3^2 by decide,← pow_add, Nat.add_sub_of_le (by omega)]
    · exfalso
      apply h.2 (3^1 * 11^1) (3^(a-1)*11^(b-1))
        ((supported_member _ _).2 ⟨by decide,by decide⟩)
        ((supported_member _ _).2 ⟨by omega,by omega⟩)
      rw [mul_mul_mul_comm (3^1),← pow_add,← pow_add, Nat.add_sub_of_le (by omega),
        Nat.add_sub_of_le (by omega)]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,par⟩)
    · exact atom_nine
    · have hb : b = 2*(b/2)+1 := by omega
      simpa only [pow_one,← hb] using atom_single_three (b/2)

private theorem supported_list {xs : List ℕ} {N : ℕ}
    (div : xs.prod ∣ 33^N) (atoms : ∀ x ∈ xs, MAtom x) :
    ∃ A B : ℕ, xs.prod = 3^A * 11^B ∧ xs.length ≤ A ∧
      A ≤ 2*xs.length ∧ (0 < B → A < 2*xs.length) := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons x xs ih =>
    simp only [List.prod_cons] at div
    obtain ⟨A,B,e,lo,hi,strict⟩ := ih ((dvd_mul_left _ _).trans div)
      (fun y hy => atoms y (List.mem_cons_of_mem _ hy))
    have dx := (dvd_mul_right x xs.prod).trans div
    rw [show 33 = 3*11 by decide,mul_pow] at dx
    obtain ⟨i,j,di,dj,rfl⟩ := Nat.dvd_mul.1 dx
    obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 di
    obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_eleven).1 dj
    have localAtom := (supported_atom a b).1 (atoms _ (by simp))
    refine ⟨a+A,b+B,?_,?_⟩
    · rw [List.prod_cons,e,pow_add,pow_add,mul_mul_mul_comm]
    · rw [List.length_cons]
      omega

private theorem exponent_bound {A B N : ℕ} (e : 3^A * 11^B = 3^N * 11^N) :
    A = N := by
  have le (a b c d : ℕ) (h : 3^a * 11^b = 3^c * 11^d) : c ≤ a := by
    by_contra! lt
    have h1 : 3^a * 3 ∣ 3^a * 11^b := by
      rw [h, ← pow_succ]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ lt) _
    exact no_three_pow b ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^a)).1 h1)
  exact le_antisymm (le _ _ _ _ e.symm) (le _ _ _ _ e)

theorem lengths_33 {N L : ℕ} (hN : 0 < N) :
    Length (33^N) L ↔ N / 2 + 1 ≤ L ∧ L ≤ N := by
  constructor
  · rintro ⟨xs,hx,rfl,atoms⟩
    obtain ⟨A,B,e,lo,_,st⟩ := supported_list (dvd_of_eq hx) atoms
    rw [show 33 = 3*11 by decide,mul_pow] at hx
    have h := e.symm.trans hx
    have ea := exponent_bound h
    have bp : 0 < B := by
      rw [ea] at h
      have be : 11^B = 11^N := Nat.eq_of_mul_eq_mul_left (by positivity) h
      by_contra! bz
      have : B < N := by omega
      exact (Nat.pow_lt_pow_right (by decide : 1 < 11) this).ne be
    have := st bp
    omega
  · rintro ⟨lo,hi⟩
    let q := N-L
    let r := 2*L-N-1
    have cnt : q+r+1 = L := by unfold q r; omega
    have exp : 2*q+r+1 = N := by unfold q r; omega
    refine ⟨List.replicate q 9 ++ List.replicate r 33 ++ [3*11^(2*q+1)],?_,?_,?_⟩
    · simp only [List.prod_append,List.prod_replicate,List.prod_cons,List.prod_nil,mul_one]
      rw [show 9 = 3^2 by decide,show 33 = 3*11 by decide,← pow_mul,mul_pow,mul_pow,
        ← exp,pow_succ,pow_add,pow_succ,pow_add,pow_succ]
      ring
    · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    · intro x mem
      simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at mem
      rcases mem with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | rfl)
      · exact atom_nine
      · exact atom_single_three 0
      · exact atom_single_three q

/-! ### Converse with the modulus left free -/

/-- Use the same ordered, nonunit convention at every modulus. -/
def fiber (m : ℕ) (h : ℝ) : Set (ℕ × ℕ) :=
  {p | Nonunit m p.1 ∧ Nonunit m p.2 ∧ Real.sqrt (↑(p.1*p.2 : ℕ)) = h}

theorem fiber_eight (h : ℝ) : fiber 8 h = atHeight h := by
  ext p
  simp only [fiber,atHeight,Set.mem_ofPred_eq,nonunit_eight]

theorem fiber_nat (m n a b : ℕ) : (a,b) ∈ fiber m (n : ℝ) ↔
    Nonunit m a ∧ Nonunit m b ∧ a*b = n^2 := by
  have eq : (n : ℝ) = Real.sqrt (↑(n^2 : ℕ)) := by
    rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  simp only [fiber,Set.mem_ofPred_eq]
  rw [eq,Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_inj]

private theorem off_diagonal {m : ℕ} (ha : Nonunit m a) (hb : Nonunit m b)
    (lt : a < b) (eq : a*b = 33^2) : m ∣ 8 := by
  have lo := ha.1
  have hi : a < 33 := by nlinarith
  have list : (a = 3 ∧ b = 363) ∨ (a = 9 ∧ b = 121) ∨ (a = 11 ∧ b = 99) := by
    interval_cases a <;> omega
  rcases list with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ((shifted m 2).1 ha.2).trans (by decide)
  · exact (shifted m 8).1 ha.2
  · exact (Nat.dvd_gcd ((shifted m 10).1 ha.2) ((shifted m 98).1 hb.2)).trans (by decide)

private theorem triple_divides_eight {m : ℕ} (h : (fiber m 33).ncard = 3) : m ∣ 8 := by
  by_contra hn
  have only (p : ℕ × ℕ) (hp : p ∈ fiber m 33) : p = (33,33) := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb,eq⟩ := (fiber_nat m 33 a b).1 hp
    rcases lt_trichotomy a b with lt|rfl|gt
    · exact (hn (off_diagonal ha hb lt eq)).elim
    · have ae : a = 33 := by nlinarith
      rw [ae]
    · exact (hn (off_diagonal hb ha gt (by rw [mul_comm,eq]))).elim
  obtain ⟨x,y,z,ne,_,_,e⟩ := Set.ncard_eq_three.mp h
  exact ne ((only x (by rw [e]; simp)).trans (only y (by rw [e]; simp)).symm)

private theorem small_modulus {m : ℕ} (d : m ∣ 2) : (fiber m 33).ncard ≠ 3 := by
  intro h
  obtain ⟨x,y,z,_,_,_,e⟩ := Set.ncard_eq_three.mp h
  have witness (a b : ℕ) (ha : 1 < a ∧ ∃ j : ℕ, a = 1+2*j)
      (hb : 1 < b ∧ ∃ j : ℕ, b = 1+2*j) (eq : a*b = 33^2) :
      a = x.1 ∨ a = y.1 ∨ a = z.1 := by
    have mem : (a,b) ∈ fiber m 33 := (fiber_nat m 33 a b).2
      ⟨⟨ha.1,member_of_dvd d ha.2⟩,⟨hb.1,member_of_dvd d hb.2⟩,eq⟩
    rw [e] at mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl | rfl | rfl <;> simp
  have w1 := witness 3 363 ⟨by decide,1,rfl⟩ ⟨by decide,181,rfl⟩ rfl
  have w2 := witness 9 121 ⟨by decide,4,rfl⟩ ⟨by decide,60,rfl⟩ rfl
  have w3 := witness 11 99 ⟨by decide,5,rfl⟩ ⟨by decide,49,rfl⟩ rfl
  have w4 := witness 33 33 ⟨by decide,16,rfl⟩ ⟨by decide,16,rfl⟩ rfl
  omega

private theorem four_at_21_small (ha : Nonunit 4 a) (lt : a ≤ b) (eq : a*b = 21^2) :
    (a = 9 ∧ b = 49) ∨ (a = 21 ∧ b = 21) := by
  have hi : a ≤ 21 := by nlinarith
  obtain ⟨lo,j,mem⟩ := ha
  have list : a = 5 ∨ a = 9 ∨ a = 13 ∨ a = 17 ∨ a = 21 := by omega
  rcases list with rfl|rfl|rfl|rfl|rfl <;> omega

theorem four_at_21 : (fiber 4 21).ncard = 3 := by
  refine Set.ncard_eq_three.mpr ⟨(9,49),(21,21),(49,9),by decide,by decide,by decide,?_⟩
  ext ⟨a,b⟩
  rw [show (21:ℝ) = ↑(21:ℕ) by norm_num, fiber_nat]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,eq⟩
    rcases Nat.le_total a b with lt|lt
    · have := four_at_21_small ha lt eq
      omega
    · have := four_at_21_small hb lt (by rw [mul_comm,eq])
      omega
  · have u : Nonunit 4 9 := ⟨by decide,2,rfl⟩
    have v : Nonunit 4 21 := ⟨by decide,5,rfl⟩
    have w : Nonunit 4 49 := ⟨by decide,12,rfl⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨u,w,rfl⟩
    · exact ⟨v,v,rfl⟩
    · exact ⟨w,u,rfl⟩

theorem triple_at_33_iff (m : ℕ) : (fiber m 33).ncard = 3 ↔ m = 4 ∨ m = 8 := by
  constructor
  · intro h
    have dv := triple_divides_eight h
    have sm : ¬m ∣ 2 := fun d => small_modulus d h
    obtain ⟨i,e⟩ := dv
    have mp : 0 < m := by by_contra! le; rw [show m = 0 by omega,zero_mul] at e; omega
    have le : m ≤ 8 := by
      have ip : 0 < i := by by_contra! hn; rw [show i = 0 by omega,mul_zero] at e; omega
      exact e.symm ▸ Nat.le_mul_of_pos_right _ ip
    interval_cases m <;> omega
  · rintro (rfl|rfl)
    · have eq : fiber 4 33 = fiber 8 33 := by
        ext ⟨a,b⟩
        change (a,b) ∈ fiber 4 (↑(33:ℕ)) ↔ (a,b) ∈ fiber 8 (↑(33:ℕ))
        rw [fiber_nat,fiber_nat]
        constructor
        · rintro ⟨ha,hb,e⟩
          have d (x y : ℕ) (hx : Nonunit 4 x) (hy : Nonunit 4 y) (xy : x*y = 33^2) :
              x % 8 = 1 := by
            obtain ⟨i,hi⟩ := hx.2
            obtain ⟨j,hj⟩ := hy.2
            have small (r s : ℕ) (lo : 1 < r) (k : ℕ) (mem : r = 1+4*k)
                (ord : r ≤ s) (prod : r*s = 33^2) : r%8 = 1 ∧ s%8 = 1 := by
              have rl : r ≤ 33 := by nlinarith
              have kl : k ≤ 8 := by omega
              interval_cases k <;> subst r <;> omega
            rcases Nat.le_total x y with lt|lt
            · exact (small x y hx.1 i hi lt xy).1
            · exact (small y x hy.1 j hj lt (by rw [mul_comm,xy])).2
          exact ⟨(nonunit_eight a).2 ⟨ha.1,d a b ha hb e⟩,
            (nonunit_eight b).2 ⟨hb.1,d b a hb ha (by rw [mul_comm,e])⟩,e⟩
        · rintro ⟨ha,hb,e⟩
          exact ⟨⟨ha.1,member_of_dvd (by decide : 4 ∣ 8) ha.2⟩,
            ⟨hb.1,member_of_dvd (by decide : 4 ∣ 8) hb.2⟩,e⟩
      rw [eq,fiber_eight]
      exact height_33_is_least.1
    · rw [fiber_eight]
      exact height_33_is_least.1

/-- Among all positive moduli, the first triple occurs at 33 only for eight.
The zero-modulus convention admits only the unit and gives no triples. -/
theorem first_modulus_iff (m : ℕ) :
    IsLeast {h : ℝ | (fiber m h).ncard = 3} 33 ↔ m = 8 := by
  constructor
  · intro h
    rcases (triple_at_33_iff m).1 h.1 with rfl | me
    · have bad : (33:ℝ) ≤ 21 := h.2 four_at_21
      norm_num at bad
    · exact me
  · rintro rfl
    simp_rw [fiber_eight]
    exact height_33_is_least

theorem odd_squares_iff (m : ℕ) : (∀ a : ℕ, Odd a → Member m (a^2)) ↔ m ∣ 8 := by
  constructor
  · intro h
    exact (shifted m 8).1 (h 3 (by decide))
  · intro d a ha
    exact member_of_dvd d ((member_eight _).2 (odd_square (Nat.odd_iff.mp ha)))

end TriOctagon.SRGHilbert
