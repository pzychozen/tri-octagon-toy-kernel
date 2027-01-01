module

public import TriOctagon.SRGHilbert

/-!
# First common height on distinct radii

Real geometry and a spacing argument give a lower bound before any
classification of the ordered fibre. Its attainability is a square test.
The length-one control uses the same radius comparison.
-/

@[expose] public section
namespace TriOctagon.SRGShared

open TriOctagon.SRGHilbert

/-- The sum is twice the radius. Equal sums exclude mere reflections. -/
def Shared (k : ℕ) (h : ℝ) : Prop :=
  ∃ a b c d : ℕ, (a,b) ∈ fiber k h ∧ (c,d) ∈ fiber k h ∧ a+b < c+d

noncomputable def radius (a b : ℕ) : ℝ := ((a : ℝ) + b) / 2

noncomputable def position (a b : ℕ) : ℝ := ((a : ℝ) - b) / 2

noncomputable def bound (k : ℕ) : ℝ := ((k : ℝ)+1) + k * Real.sqrt ((k : ℝ)+1)

variable {k a b c d : ℕ} {h : ℝ}

theorem coordinates (a b : ℕ) :
    radius a b + position a b = a ∧ radius a b - position a b = b ∧
    radius a b ^ 2 - position a b ^ 2 = (a : ℝ) * b := by
  unfold radius position
  constructor
  · ring
  constructor <;> ring

theorem radius_lt : radius a b < radius c d ↔ a+b < c+d := by
  unfold radius
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  norm_cast

theorem shared_iff_radii :
    Shared k h ↔ ∃ a b c d : ℕ, (a,b) ∈ fiber k h ∧ (c,d) ∈ fiber k h ∧
      radius a b ≠ radius c d := by
  constructor
  · rintro ⟨a,b,c,d,x,y,z⟩
    exact ⟨a,b,c,d,x,y,(radius_lt.mpr z).ne⟩
  · rintro ⟨a,b,c,d,x,y,z⟩
    rcases lt_or_gt_of_ne z with e|e
    · exact ⟨a,b,c,d,x,y,radius_lt.mp e⟩
    · exact ⟨c,d,a,b,y,x,radius_lt.mp e⟩

/-- Continuous endpoint conditions, without a discrete grid. -/
theorem interval {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y)
    (hp : 0 < h) (eq : x*y = h^2) :
    m ≤ h ∧ h ≤ (x+y)/2 ∧ (x+y)/2 ≤ (h^2+m^2)/(2*m) ∧
    (h = (x+y)/2 ↔ x = y) ∧ ((x+y)/2 = (h^2+m^2)/(2*m) ↔ x = m ∨ y = m) := by
  have p : 0 < 2*m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul hx hy hm.le (hm.le.trans hx)]
  · nlinarith [sq_nonneg (x-y)]
  · rw [le_div_iff₀ p]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · constructor
    · rintro rfl
      have z : (x-y)^2 = 0 := by nlinarith
      nlinarith
    · rintro rfl
      nlinarith
  · rw [eq_div_iff p.ne']
    have : (x+y)/2 * (2*m) = h^2+m^2 ↔ (x-m)*(y-m) = 0 := by
      constructor <;> intro e <;> nlinarith
    rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Every radius in the interval is realized if the sides are real. -/
theorem continuous_iff {m r : ℝ} (hm : 0 < m) (hp : 0 < h) :
    (∃ x y : ℝ, m ≤ x ∧ m ≤ y ∧ x*y = h^2 ∧ (x+y)/2 = r) ↔
    m ≤ h ∧ h ≤ r ∧ r ≤ (h^2+m^2)/(2*m) := by
  constructor
  · rintro ⟨x,y,hx,hy,eq,rfl⟩
    obtain ⟨p,q,u,_⟩ := interval hm hx hy hp eq
    exact ⟨p,q,u⟩
  · rintro ⟨lo,mid,hi⟩
    rw [le_div_iff₀ (by linarith : 0 < 2*m)] at hi
    let s := Real.sqrt (r^2-h^2)
    have sp : 0 ≤ s := Real.sqrt_nonneg _
    have sq : s^2 = r^2-h^2 := Real.sq_sqrt (by nlinarith)
    refine ⟨r+s,r-s,by linarith,?_,?_,by ring⟩
    · nlinarith [sq_nonneg (r-m-s)]
    · nlinarith

/-- An interval wide enough for the mandatory separation forces the height
bound. Equality forces the two radii to occupy the two endpoints. -/
theorem room {m g r s : ℝ} (hm : 0 < m) (lo : m ≤ h) (left : h ≤ r)
    (gap : r + g^2/2 ≤ s) (right : s ≤ (h^2+m^2)/(2*m)) :
    m + g * Real.sqrt m ≤ h ∧
    (h = m + g * Real.sqrt m → r = h ∧ s = (h^2+m^2)/(2*m)) := by
  have p : 0 < 2*m := by linarith
  have w := (le_div_iff₀ p).mp (show h+g^2/2 ≤ (h^2+m^2)/(2*m) by linarith)
  have sq : (g * Real.sqrt m)^2 = g^2*m := by rw [mul_pow, Real.sq_sqrt hm.le]
  constructor
  · have cmp : (g * Real.sqrt m)^2 ≤ (h-m)^2 := by nlinarith only [w,sq]
    by_contra! e
    have strict : (h-m)^2 < (g * Real.sqrt m)^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    exact (not_lt.mpr cmp) strict
  · intro e
    have eq : (h-m)^2 = g^2*m := by rw [e, add_sub_cancel_left, sq]
    have q : h+g^2/2 = (h^2+m^2)/(2*m) := by
      rw [eq_div_iff p.ne']
      nlinarith only [eq]
    constructor <;> linarith

/-- A product on the grid determines its diameter modulo the squared step. -/
theorem grid_identity (k m n : ℕ) :
    (1+k*m)*(1+k*n)+1 = (1+k*m)+(1+k*n)+k^2*(m*n) := by
  ring

theorem diameter_step (ha : Member k a) (hb : Member k b)
    (hc : Member k c) (hd : Member k d) (eq : a*b = c*d) (lt : a+b < c+d) :
    ∃ j : ℕ, c+d = a+b+k^2*(j+1) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  obtain ⟨p,rfl⟩ := hc
  obtain ⟨q,rfl⟩ := hd
  have same := congrArg (· + 1) eq
  rw [grid_identity, grid_identity] at same
  have strict : p*q < m*n := by
    by_contra! hn
    have := Nat.mul_le_mul_left (k^2) hn
    omega
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show p*q+1 ≤ m*n from strict)
  rw [e, mul_add, mul_add, mul_one] at same
  exact ⟨j, by rw [mul_add,mul_one]; omega⟩

theorem fiber_product (x : (a,b) ∈ fiber k h) :
    0 < h ∧ (a : ℝ)*b = h^2 := by
  obtain ⟨ha,hb,eq⟩ := x
  change Real.sqrt (↑(a*b : ℕ)) = h at eq
  rw [← eq, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
  have a0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a from lt_trans Nat.zero_lt_one ha.1)
  have b0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b from lt_trans Nat.zero_lt_one hb.1)
  exact ⟨Real.sqrt_pos.2 (mul_pos a0 b0),rfl⟩

theorem same_product (x : (a,b) ∈ fiber k h) (y : (c,d) ∈ fiber k h) : a*b = c*d := by
  exact_mod_cast ((fiber_product x).2.trans (fiber_product y).2.symm)

theorem radius_step (x : (a,b) ∈ fiber k h) (y : (c,d) ∈ fiber k h) (lt : a+b < c+d) :
    ∃ j : ℕ, radius c d = radius a b + (k : ℝ)^2 * ((j : ℝ)+1) / 2 := by
  obtain ⟨j,e⟩ := diameter_step x.1.2 x.2.1.2 y.1.2 y.2.1.2 (same_product x y) lt
  have e' : (c : ℝ) + d = (a : ℝ) + b + (k : ℝ)^2 * ((j : ℝ)+1) := by
    exact_mod_cast e
  exact ⟨j, by unfold radius; rw [e', add_div]⟩

theorem radius_gap (x : (a,b) ∈ fiber k h) (y : (c,d) ∈ fiber k h) (lt : a+b < c+d) :
    radius a b + (k : ℝ)^2 / 2 ≤ radius c d := by
  obtain ⟨j,e⟩ := radius_step x y lt
  rw [e]
  nlinarith only [mul_nonneg (sq_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) j)]

theorem fiber_interval (x : (a,b) ∈ fiber k h) :
    (k : ℝ)+1 ≤ h ∧ h ≤ radius a b ∧
    radius a b ≤ (h^2+((k : ℝ)+1)^2)/(2*((k : ℝ)+1)) ∧
    (h = radius a b ↔ a = b) ∧
    (radius a b = (h^2+((k : ℝ)+1)^2)/(2*((k : ℝ)+1)) ↔ a = k+1 ∨ b = k+1) := by
  have ha : (k : ℝ)+1 ≤ a := by exact_mod_cast nonunit_bound x.1
  have hb : (k : ℝ)+1 ≤ b := by exact_mod_cast nonunit_bound x.2.1
  obtain ⟨p,q,r,s,u⟩ := interval (by positivity) ha hb (fiber_product x).1 (fiber_product x).2
  exact ⟨p,q,r,by unfold radius; rw [s, Nat.cast_inj], by unfold radius; rw [u]; norm_cast⟩

/-- Lower bound with the complete geometric equality conditions for any two
witnesses. The inner split is balanced and an outer side is shortest. -/
theorem bound_cases (x : (a,b) ∈ fiber k h) (y : (c,d) ∈ fiber k h) (lt : a+b < c+d) :
    bound k ≤ h ∧ (h = bound k → radius a b = h ∧
      radius c d = (h^2+((k : ℝ)+1)^2)/(2*((k : ℝ)+1)) ∧ a = b ∧ (c = k+1 ∨ d = k+1)) := by
  obtain ⟨lo,left,_,inner,_⟩ := fiber_interval x
  obtain ⟨_,_,right,_,outer⟩ := fiber_interval y
  obtain ⟨p,q⟩ := room (by positivity) lo left (radius_gap x y lt) right
  refine ⟨p,fun e => ?_⟩
  obtain ⟨r,s⟩ := q e
  exact ⟨r,s,inner.mp r.symm,outer.mp s⟩

theorem shared_lower (_hk : 1 < k) (s : Shared k h) : bound k ≤ h := by
  obtain ⟨a,b,c,d,x,y,lt⟩ := s
  exact (bound_cases x y lt).1

/-- The apex is already a grid length. It forces an integral square root. -/
theorem square_of_bound (hk : 1 < k) (s : Shared k (bound k)) :
    ∃ t : ℕ, k+1 = t^2 := by
  obtain ⟨a,b,c,d,x,y,lt⟩ := s
  obtain ⟨e,_,ab,_⟩ := (bound_cases x y lt).2 rfl
  have q : (a : ℝ) = (k : ℝ)+1 + k * Real.sqrt ((k : ℝ)+1) := by
    change (a : ℝ) = bound k
    rw [← e]
    unfold radius
    rw [← ab]
    ring
  obtain ⟨p,j,hj⟩ := x.1
  change 1 < a at p
  change a = 1 + k*j at hj
  cases j with
  | zero => simp [hj] at p
  | succ t =>
    refine ⟨t, ?_⟩
    have kn : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have r : (t : ℝ) = Real.sqrt ((k : ℝ)+1) := by
      rw [hj] at q
      push_cast at q
      apply mul_left_cancel₀ kn
      linarith
    have s : (k : ℝ)+1 = (t : ℝ)^2 := by rw [r,Real.sq_sqrt (by positivity)]
    exact_mod_cast s

variable {t : ℕ}

theorem bound_eq (ht : k+1 = t^2) : bound k = (↑(k+1+k*t : ℕ)) := by
  have e : Real.sqrt ((k : ℝ)+1) = (t : ℝ) := by
    rw [show (k : ℝ)+1 = (t : ℝ)^2 by exact_mod_cast ht, Real.sqrt_sq (Nat.cast_nonneg _)]
  unfold bound
  rw [e]
  push_cast
  rfl

theorem square_witness (hk : 1 < k) (ht : k+1 = t^2) :
    (k+1+k*t,k+1+k*t) ∈ fiber k (bound k) ∧
    (k+1,1+k*(k+1+2*t)) ∈ fiber k (bound k) ∧
    k+1 + (1+k*(k+1+2*t)) = k+1+k*t + (k+1+k*t) + k^2 := by
  rw [bound_eq ht,fiber_nat,fiber_nat]
  have ha : Nonunit k (k+1+k*t) := ⟨by omega,t+1,by ring⟩
  have hb : Nonunit k (k+1) := ⟨by omega,1,by ring⟩
  have hc : Nonunit k (1+k*(k+1+2*t)) := ⟨by nlinarith,k+1+2*t,rfl⟩
  refine ⟨⟨ha,ha,by ring⟩,⟨hb,hc,?_⟩,by ring⟩
  nlinarith only [congrArg (fun x => k^2*x) ht]

theorem at_bound_iff (hk : 1 < k) : Shared k (bound k) ↔ ∃ t : ℕ, k+1 = t^2 := by
  refine ⟨square_of_bound hk,?_⟩
  rintro ⟨t,ht⟩
  obtain ⟨x,y,e⟩ := square_witness hk ht
  exact ⟨_,_,_,_,x,y,by rw [e]; exact Nat.lt_add_of_pos_right (by positivity)⟩

theorem square_least (hk : 1 < k) (ht : k+1 = t^2) :
    IsLeast {h : ℝ | Shared k h} (↑(k+1+k*t : ℕ)) := by
  rw [← bound_eq ht]
  exact ⟨(at_bound_iff hk).mpr ⟨t,ht⟩, fun _ s => shared_lower hk s⟩

theorem first_square_step : IsLeast {k : ℕ | 3 < k ∧ Shared k (bound k)} 8 := by
  refine ⟨⟨by decide,(at_bound_iff (by decide : 1 < 8)).mpr ⟨3,rfl⟩⟩,?_⟩
  rintro k ⟨hk,x⟩
  obtain ⟨t,ht⟩ := square_of_bound (by omega) x
  have h : 3 ≤ t := by
    by_contra! e
    interval_cases t <;> norm_num at ht <;> omega
  nlinarith

theorem eight_least : IsLeast {h : ℝ | Shared 8 h} 33 := by
  simpa using square_least (by decide : 1 < 8) (by decide : 8+1 = 3^2)

/-- Keep the grid and the same observation, now allowing side length one. -/
def unitFiber (k : ℕ) (h : ℝ) : Set (ℕ × ℕ) :=
  {p | Member k p.1 ∧ Member k p.2 ∧ Real.sqrt (↑(p.1*p.2 : ℕ)) = h}

def WithUnit (k : ℕ) (h : ℝ) : Prop :=
  ∃ a b c d : ℕ, (a,b) ∈ unitFiber k h ∧ (c,d) ∈ unitFiber k h ∧ a+b < c+d

private theorem member_pos (x : Member k a) : 1 ≤ a := by
  obtain ⟨j,rfl⟩ := x
  omega

/-- With the unit, sharing is exactly attainability in the original model.
The split with one side of length one lies on the largest possible circle. -/
theorem withUnit_iff : WithUnit k h ↔ (fiber k h).Nonempty := by
  constructor
  · rintro ⟨a,b,c,d,x,y,lt⟩
    obtain ⟨ha,hb,ea⟩ := x
    obtain ⟨hc,hd,ec⟩ := y
    have same : a*b = c*d := by
      have e : Real.sqrt (↑(a*b : ℕ)) = Real.sqrt (↑(c*d : ℕ)) := ea.trans ec.symm
      exact Nat.cast_injective (R := ℝ)
        ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp e)
    have a1 : 1 ≤ a := member_pos ha
    have b1 : 1 ≤ b := member_pos hb
    have c1 : 1 ≤ c := member_pos hc
    have d1 : 1 ≤ d := member_pos hd
    have hi : c+d ≤ c*d+1 := by nlinarith
    refine ⟨(a,b),⟨?_,ha⟩,⟨?_,hb⟩,ea⟩
    · change 1 < a
      by_contra! hn
      rw [show a = 1 by omega, one_mul] at same
      omega
    · change 1 < b
      by_contra! hn
      rw [show b = 1 by omega, mul_one] at same
      omega
  · rintro ⟨⟨a,b⟩,⟨ha,ma⟩,⟨hb,mb⟩,e⟩
    change 1 < a at ha
    change 1 < b at hb
    refine ⟨a,b,1,a*b,⟨ma,mb,e⟩,⟨⟨0,by simp⟩,member_mul ma mb,?_⟩,by nlinarith⟩
    change Real.sqrt (↑(1*(a*b) : ℕ)) = h
    rw [one_mul]
    exact e

theorem unit_least (hk : 1 < k) : IsLeast {h : ℝ | WithUnit k h} (↑(k+1 : ℕ)) := by
  constructor
  · apply withUnit_iff.mpr
    have u : Nonunit k (k+1) := ⟨by omega,1,by ring⟩
    exact ⟨(k+1,k+1),(fiber_nat _ _ _ _).mpr ⟨u,u,by ring⟩⟩
  · intro h s
    obtain ⟨⟨a,b⟩,x⟩ := withUnit_iff.mp s
    push_cast
    exact (fiber_interval x).1

/-- The length-one variant has the same three roles at its own boundary. -/
theorem unit_fiber_eq (k : ℕ) :
    unitFiber k (↑(k+1 : ℕ)) = {(1,(k+1)^2),(k+1,k+1),((k+1)^2,1)} := by
  have u : Member k (k+1) := ⟨1,by ring⟩
  have s : Member k ((k+1)^2) := by rw [sq]; exact member_mul u u
  have o : Member k 1 := ⟨0,by simp⟩
  have eq : Real.sqrt (↑((k+1)^2 : ℕ)) = (↑(k+1 : ℕ)) := by
    rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  ext ⟨a,b⟩
  simp only [unitFiber,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,e⟩
    have p : a*b = (k+1)^2 := by
      exact Nat.cast_injective (R := ℝ)
        ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (e.trans eq.symm))
    rcases (member_pos ha).eq_or_lt with rfl|a1
    · rw [one_mul] at p
      exact Or.inl ⟨rfl,p⟩
    rcases (member_pos hb).eq_or_lt with rfl|b1
    · rw [mul_one] at p
      exact Or.inr (Or.inr ⟨p,rfl⟩)
    have aa := nonunit_bound (show Nonunit k a from ⟨a1,ha⟩)
    have bb := nonunit_bound (show Nonunit k b from ⟨b1,hb⟩)
    have e1 : a = k+1 := by nlinarith
    have e2 : b = k+1 := by nlinarith
    exact Or.inr (Or.inl ⟨e1,e2⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨o,s,by rw [one_mul]; exact eq⟩
    · exact ⟨u,u,by rw [← sq]; exact eq⟩
    · exact ⟨s,o,by rw [mul_one]; exact eq⟩

theorem unit_count (hk : 1 < k) : (unitFiber k (↑(k+1 : ℕ))).ncard = 3 := by
  have p : 1 < (k+1)^2 := by nlinarith
  refine Set.ncard_eq_three.mpr ⟨(1,(k+1)^2),(k+1,k+1),((k+1)^2,1),?_,?_,?_,unit_fiber_eq k⟩
  all_goals simp only [ne_eq,Prod.mk.injEq]; omega

end TriOctagon.SRGShared
