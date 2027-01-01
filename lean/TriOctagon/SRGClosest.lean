module

public import TriOctagon.SRGShared
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# The first shared height at an arbitrary step

Each pair is specified by its two positive progression indices. Equal products
at different diameters have a normal form. It forces the outer shorter side
and the number of diameter gaps to be minimal at the first shared height.
The remaining choice minimizes the sum of two factors of the step plus one.
-/

@[expose] public section
namespace TriOctagon.SRGClosest

open TriOctagon.SRGHilbert TriOctagon.SRGShared

def L (k a : ℕ) : ℕ := 1 + k * a

/-- A closest pair of divisors, with either order allowed. -/
def Closest (k u v : ℕ) : Prop :=
  u * v = k + 1 ∧ ∀ x y : ℕ, x * y = k + 1 → u + v ≤ x + y

def firstSq (k u v : ℕ) : ℕ := (k+1) * ((k+u) * (k+v))

variable {k a b r s u v x y j : ℕ}

theorem exists_closest (k : ℕ) : ∃ u v, Closest k u v := by
  classical
  have ex : ∃ n : ℕ, ∃ u v : ℕ, u*v = k+1 ∧ n = u+v :=
    ⟨1 + (k+1), 1, k+1, one_mul _, rfl⟩
  obtain ⟨u,v,huv,e⟩ := Nat.find_spec ex
  exact ⟨u,v,huv, fun x y h => e ▸ Nat.find_min' ex ⟨x,y,h,rfl⟩⟩

theorem pair_unique (add : a+b = x+y) (mul : a*b = x*y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  zify at add mul
  have p : ((a:ℤ)-x) * (a-y) = 0 := by
    nlinarith [congrArg (fun z : ℤ => (a:ℤ)*z) add]
  rcases mul_eq_zero.mp p with h|h <;> omega

theorem Closest.unique (h : Closest k u v) (g : Closest k x y) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) :=
  pair_unique (le_antisymm (h.2 x y g.1) (g.2 u v h.1)) (h.1.trans g.1.symm)

private theorem shorter (ha : 0 < a) (hrs : r ≤ s)
    (gap : a+b < r+s) (lt : r*s < a*b) : r < a := by
  by_contra! hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  have g : a*b < a*(i+s) := Nat.mul_lt_mul_of_pos_left (by omega) ha
  nlinarith [Nat.mul_le_mul_right i (show a ≤ s by omega)]

/-- The outer indices are r,s in increasing order. The inner indices can be
in either order. The diameter difference is exactly k² times j. -/
theorem normal_form (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hrs : r ≤ s) (gap : a+b < r+s) (eq : L k a * L k b = L k r * L k s) :
    ∃ x y j : ℕ, 0 < x ∧ 0 < y ∧ 0 < j ∧
      a = r+x ∧ b = r+y ∧ s = r+x+y+k*j ∧ x*y = L k r*j := by
  have e : a+b+k*(a*b) = r+s+k*(r*s) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    unfold L at eq
    nlinarith only [eq]
  have p : r*s < a*b := by
    by_contra! hn
    have := Nat.mul_le_mul_left k hn
    omega
  have la := shorter ha hrs gap p
  have lb := shorter hb hrs (show b+a < r+s by omega) (by rw [mul_comm b]; exact p)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le p.le
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le la.le
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le lb.le
  rw [hj,mul_add] at e
  have he : s = r+x+y+k*j := by omega
  refine ⟨x,y,j,by omega,by omega,by omega,rfl,rfl,he,?_⟩
  rw [he] at hj
  unfold L
  nlinarith only [hj]

theorem realize_normal_form (h : x*y = L k r*j) :
    L k (r+x) * L k (r+y) = L k r * L k (r+x+y+k*j) := by
  unfold L at *
  nlinarith only [congrArg (fun z : ℕ => k*k*z) h]

theorem outer_formula (h : u*v = k+1) :
    L k 1 * L k (1+u+v+k) = firstSq k u v := by
  unfold L firstSq
  have e : 1 + k*(1+u+v+k) = (k+u)*(k+v) := by nlinarith only [h]
  rw [e, mul_one, add_comm 1 k]

private theorem lmono (k : ℕ) (h : a ≤ b) : L k a ≤ L k b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left k h) 1

private theorem lstrict (hk : 0 < k) (h : a < b) : L k a < L k b :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hk) 1

/-- Already the factorization 1 · (k+1) beats every event with r or j ≥ 2. -/
theorem force_minimum (hk : 1 < k) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hj : 0 < j) (prod : x*y = L k r*j)
    (lim : L k r * L k (r+x+y+k*j) ≤ L k 1 * L k (2*k+3)) :
    r = 1 ∧ j = 1 := by
  have hkj := Nat.le_mul_of_pos_right k hj
  have hkr := Nat.le_mul_of_pos_right k hr
  have er : r = 1 := by
    by_contra hn
    have l := Nat.mul_le_mul (lmono k (show 2 ≤ r by omega))
      (lmono k (show k+4 ≤ r+x+y+k*j by omega))
    have e := l.trans lim
    unfold L at e
    nlinarith
  have side : 3 ≤ x+y := by
    by_contra! hn
    have low := Nat.le_mul_of_pos_right (L k r) hj
    rw [show x = 1 by omega,show y = 1 by omega,one_mul] at prod
    unfold L at prod low
    omega
  refine ⟨er,?_⟩
  subst r
  by_contra hn
  have l := Nat.mul_le_mul_left k (show 2 ≤ j by omega)
  have e := lstrict (show 0 < k by omega) (show 2*k+3 < 1+x+y+k*j by omega)
  exact (Nat.not_lt_of_ge lim)
    (Nat.mul_lt_mul_of_pos_left e (show 0 < L k 1 by unfold L; omega))

theorem collision_at_most (hk : 1 < k) (hc : Closest k u v)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hrs : r ≤ s)
    (gap : a+b < r+s) (eq : L k a * L k b = L k r * L k s)
    (lim : L k r * L k s ≤ firstSq k u v) :
    r = 1 ∧ s = 1+u+v+k ∧
    ((a = 1+u ∧ b = 1+v) ∨ (a = 1+v ∧ b = 1+u)) := by
  have pos : 0 < k := by omega
  obtain ⟨x,y,j,hx,hy,hj,ea,eb,es,hprod⟩ := normal_form pos ha hb hrs gap eq
  rw [← outer_formula hc.1] at lim
  have us := hc.2 1 (k+1) (one_mul _)
  have top := Nat.mul_le_mul_left (L k 1) (lmono k (show 1+u+v+k ≤ 2*k+3 by omega))
  rw [es] at lim
  obtain ⟨rfl,rfl⟩ := force_minimum hk hr hx hy hj hprod (lim.trans top)
  rw [mul_one] at lim es
  simp only [L,mul_one,add_comm 1 k] at hprod
  have far := hc.2 x y hprod
  have close : x+y ≤ u+v := by
    by_contra! hn
    have e := lstrict pos (show 1+u+v+k < 1+x+y+k by omega)
    exact (Nat.not_lt_of_ge lim)
      (Nat.mul_lt_mul_of_pos_left e (show 0 < L k 1 by unfold L; omega))
  have := pair_unique (le_antisymm close far) (hprod.trans hc.1.symm)
  omega

private theorem inner_formula (h : u*v = k+1) :
    L k (1+u) * L k (1+v) = firstSq k u v := by
  have hn : u*v = L k 1 * 1 := by simp only [L,mul_one,add_comm 1 k,h]
  rw [realize_normal_form hn, mul_one, outer_formula h]

theorem collision_lower (hk : 1 < k) (hc : Closest k u v)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hrs : r ≤ s)
    (gap : a+b < r+s) (eq : L k a * L k b = L k r * L k s) :
    firstSq k u v ≤ L k r * L k s := by
  by_contra! lt
  obtain ⟨rfl,es,_⟩ := collision_at_most hk hc ha hb hr hrs gap eq lt.le
  rw [es,outer_formula hc.1] at lt
  exact lt_irrefl _ lt

private theorem get_index (p : Nonunit k a) : ∃ i : ℕ, 0 < i ∧ a = L k i := by
  obtain ⟨ha,i,rfl⟩ := p
  refine ⟨i,?_,rfl⟩
  by_contra! hn
  rw [show i = 0 by omega, mul_zero] at ha
  omega

private theorem nonunit_L (hk : 0 < k) (ha : 0 < a) : Nonunit k (L k a) :=
  ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hk ha), a, rfl⟩

private theorem sum_order (hk : 0 < k) :
    L k a + L k b < L k r + L k s ↔ a+b < r+s := by
  have e (x y : ℕ) : L k x + L k y = 2 + k * (x+y) := by unfold L; ring
  rw [e, e, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left hk]

private theorem mem_sqrt {q : ℕ} :
    (a,b) ∈ fiber k (Real.sqrt (q : ℝ)) ↔ Nonunit k a ∧ Nonunit k b ∧ a*b = q := by
  simp only [fiber,Set.mem_ofPred_eq]
  rw [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_inj]

theorem shared_at (hk : 1 < k) (h : u*v = k+1) :
    Shared k (Real.sqrt (firstSq k u v : ℝ)) := by
  have pos : 0 < k := by omega
  refine ⟨L k (1+u),L k (1+v),L k 1,L k (1+u+v+k),?_,?_,?_⟩
  · exact mem_sqrt.2 ⟨nonunit_L pos (by omega),nonunit_L pos (by omega),inner_formula h⟩
  · exact mem_sqrt.2 ⟨nonunit_L pos (by omega),nonunit_L pos (by omega),outer_formula h⟩
  · exact (sum_order pos).2 (by omega)

/-- A minimum-sum factorization of the step plus one determines the least
shared real height, including when the height is irrational. -/
theorem first_least (hk : 1 < k) (hc : Closest k u v) :
    IsLeast {h : ℝ | Shared k h} (Real.sqrt (firstSq k u v : ℝ)) := by
  refine ⟨shared_at hk hc.1,?_⟩
  rintro h ⟨a,b,r,s,⟨ha,hb,ab⟩,⟨hr,hs,rs⟩,gap⟩
  change Real.sqrt (↑(a*b : ℕ)) = h at ab
  change Real.sqrt (↑(r*s : ℕ)) = h at rs
  have e : a*b = r*s := by
    have z := ab.trans rs.symm
    rwa [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_inj] at z
  rw [← rs]
  apply Real.sqrt_le_sqrt
  rw [Nat.cast_le]
  obtain ⟨i,hi,rfl⟩ := get_index ha
  obtain ⟨j,hj,rfl⟩ := get_index hb
  obtain ⟨p,hp,rfl⟩ := get_index hr
  obtain ⟨q,hq,rfl⟩ := get_index hs
  have g := (sum_order (show 0 < k by omega)).1 gap
  rcases Nat.le_total p q with le|le
  · exact collision_lower hk hc hi hj hp le g e
  · rw [mul_comm (L k p)] at e ⊢
    exact collision_lower hk hc hi hj hq le (by omega) e

private theorem maximal_outer (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (eq : L k a * L k b = L k 1 * L k s) (hi : 1+s ≤ a+b) :
    (a=1 ∧ b=s) ∨ (a=s ∧ b=1) := by
  have e : a+b+k*(a*b) = 1+s+k*(1*s) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    unfold L at eq
    nlinarith only [eq]
  have pp : 1*s ≤ a*b := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b from hb)
    nlinarith
  have p := Nat.mul_le_mul_left k pp
  exact pair_unique (by omega) (Nat.eq_of_mul_eq_mul_left hk (by omega))

/-- Both reflected marks of each radius are displayed. If the closest
divisors coincide, the two inner entries are the same apex. -/
theorem first_fiber (hk : 1 < k) (hc : Closest k u v) :
    fiber k (Real.sqrt (firstSq k u v : ℝ)) =
      {(L k 1, L k (1+u+v+k)), (L k (1+u+v+k), L k 1),
       (L k (1+u), L k (1+v)), (L k (1+v), L k (1+u))} := by
  have pos : 0 < k := by omega
  ext ⟨a,b⟩
  rw [mem_sqrt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨pa,pb,eq⟩
    obtain ⟨i,hi,rfl⟩ := get_index pa
    obtain ⟨j,hj,rfl⟩ := get_index pb
    have e := eq.trans (outer_formula hc.1).symm
    rcases lt_or_ge (i+j) (1+(1+u+v+k)) with lt|ge
    · have w := collision_at_most hk hc hi hj (by decide : 0 < 1) (by omega) lt e
        (outer_formula hc.1).le
      rcases w.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · rcases maximal_outer pos hi hj e ge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inl ⟨rfl,rfl⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      refine ⟨nonunit_L pos (by omega),nonunit_L pos (by omega),?_⟩
    · exact outer_formula hc.1
    · rw [mul_comm,outer_formula hc.1]
    · exact inner_formula hc.1
    · rw [mul_comm,inner_formula hc.1]

theorem first_finite (hk : 1 < k) (hc : Closest k u v) :
    (fiber k (Real.sqrt (firstSq k u v : ℝ))).Finite := by
  rw [first_fiber hk hc]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

theorem Closest.balanced_iff (hc : Closest k u v) :
    u = v ↔ ∃ t : ℕ, k+1 = t^2 := by
  constructor
  · rintro rfl
    exact ⟨u,by rw [sq,hc.1]⟩
  · rintro ⟨t,ht⟩
    have e : t*t = k+1 := by rw [←sq,ht]
    have l := hc.2 t t e
    have s := Nat.mul_le_mul l l
    have p := hc.1.trans e.symm
    nlinarith [sq_nonneg ((u:ℤ)-v)]

theorem first_count (hk : 1 < k) (hc : Closest k u v) :
    (fiber k (Real.sqrt (firstSq k u v : ℝ))).ncard = if u = v then 3 else 4 := by
  rw [first_fiber hk hc]
  have pos : 0 < k := by omega
  have hu : 0 < u := Nat.pos_of_mul_pos_right (show 0 < u*v by rw [hc.1]; omega)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < u*v by rw [hc.1]; omega)
  have lu := lstrict pos (show 1 < 1+u by omega)
  have lv := lstrict pos (show 1 < 1+v by omega)
  have gu := lstrict pos (show 1+u < 1+u+v+k by omega)
  have gv := lstrict pos (show 1+v < 1+u+v+k by omega)
  split
  · next h =>
    subst v
    rw [Set.insert_eq_of_mem (Set.mem_singleton _)]
    refine Set.ncard_eq_three.2 ⟨_,_,_,?_,?_,?_,rfl⟩ <;>
      simp only [ne_eq,Prod.mk.injEq] <;> omega
  · next h =>
    have ne : L k (1+u) ≠ L k (1+v) := by
      rcases lt_or_gt_of_ne h with l|l
      · exact (lstrict pos (by omega)).ne
      · exact (lstrict pos (show 1+v < 1+u by omega)).ne'
    refine Set.ncard_eq_four.2 ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,rfl⟩ <;>
      simp only [ne_eq,Prod.mk.injEq] <;> omega

theorem prime_closest (hp : Nat.Prime (k+1)) : Closest k 1 (k+1) := by
  refine ⟨one_mul _,?_⟩
  intro x y p
  rcases hp.eq_one_or_self_of_dvd x ⟨y,p.symm⟩ with rfl|h
  · rw [one_mul] at p
    omega
  · have : 0 < y := Nat.pos_of_mul_pos_left (show 0 < x*y by omega)
    omega

theorem prime_first (hk : 1 < k) (hp : Nat.Prime (k+1)) :
    IsLeast {h : ℝ | Shared k h}
      (Real.sqrt (↑((k+1)^2 * (2*k+1) : ℕ))) := by
  rw [show (k+1)^2 * (2*k+1) = firstSq k 1 (k+1) by unfold firstSq; ring]
  exact first_least hk (prime_closest hp)

/-- At step four the first event has integral height and four ordered
starts. Neither integrality nor a shared reading forces an apex. -/
theorem four_control :
    IsLeast {h : ℝ | Shared 4 h} 15 ∧
    fiber 4 15 = {(5,45),(45,5),(9,25),(25,9)} ∧ (fiber 4 15).ncard = 4 := by
  have hp : Nat.Prime (4+1) := by decide
  have hq : Real.sqrt (firstSq 4 1 5 : ℝ) = 15 := by
    rw [show firstSq 4 1 5 = 15^2 by decide, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)]
    norm_num
  rw [←hq]
  exact ⟨first_least (by decide : 1 < 4) (prime_closest hp),
    first_fiber (by decide : 1 < 4) (prime_closest hp),
    first_count (by decide : 1 < 4) (prime_closest hp)⟩

private theorem same_radius_swap {h : ℝ} (no : ¬ Shared k h)
    {p q : ℕ × ℕ} (hp : p ∈ fiber k h) (hq : q ∈ fiber k h) :
    p = q ∨ p = q.swap := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨x,y⟩
  have s : a+b=x+y := by
    rcases lt_trichotomy (a+b) (x+y) with lt|eq|gt
    · exact (no ⟨a,b,x,y,hp,hq,lt⟩).elim
    · exact eq
    · exact (no ⟨x,y,a,b,hq,hp,gt⟩).elim
  have e : Real.sqrt (↑(a*b : ℕ)) = Real.sqrt (↑(x*y : ℕ)) :=
    hp.2.2.trans hq.2.2.symm
  rw [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_inj] at e
  simpa only [Prod.swap_prod_mk, Prod.mk.injEq] using pair_unique s e

theorem triple_shared {h : ℝ} (three : (fiber k h).ncard = 3) : Shared k h := by
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := Set.ncard_eq_three.mp three
  by_contra no
  have hp : p ∈ fiber k h := by simp [eq]
  have hq : q ∈ fiber k h := by simp [eq]
  have hr : r ∈ fiber k h := by simp [eq]
  have eq1 := (same_radius_swap no hq hp).resolve_left (Ne.symm pq)
  have eq2 := (same_radius_swap no hr hp).resolve_left (Ne.symm pr)
  exact qr (eq1.trans eq2.symm)

/-- The first shared height is the least three-start height exactly for
steps one below a square. This does not assume a triple exists elsewhere. -/
theorem same_first_iff {h : ℝ} (hk : 1 < k)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    IsLeast {z : ℝ | (fiber k z).ncard = 3} h ↔ ∃ t : ℕ, k+1 = t^2 := by
  obtain ⟨u,v,hc⟩ := exists_closest k
  have count : (fiber k h).ncard = if u = v then 3 else 4 := by
    rw [first.unique (first_least hk hc)]
    exact first_count hk hc
  rw [← hc.balanced_iff]
  constructor
  · intro t
    have e : (fiber k h).ncard = 3 := t.1
    rw [count] at e
    split at e <;> omega
  · intro eq
    rw [ite_eq_left eq] at count
    exact ⟨count, fun _ ht => first.2 (triple_shared ht)⟩

/-- The first shared height always uses exactly the minimum diameter gap,
even when the geometric bound on height is strict. -/
theorem first_diameters (hk : 1 < k) (hc : Closest k u v) :
    (fun p : ℕ × ℕ => p.1 + p.2) '' fiber k (Real.sqrt (firstSq k u v : ℝ)) =
      {2*(k+1)+k*(u+v)+k^2, 2*(k+1)+k*(u+v)} := by
  have outer : L k 1 + L k (1+u+v+k) = 2*(k+1)+k*(u+v)+k^2 := by unfold L; ring
  have inner : L k (1+u) + L k (1+v) = 2*(k+1)+k*(u+v) := by unfold L; ring
  rw [first_fiber hk hc]
  simp only [Set.image_insert_eq,Set.image_singleton,
    add_comm (L k (1+u+v+k)) (L k 1),add_comm (L k (1+v)) (L k (1+u)),outer,inner]
  simp

end TriOctagon.SRGClosest
