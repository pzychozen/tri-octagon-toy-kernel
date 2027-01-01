module

public import TriOctagon.MassShell
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Factorization.Basic

/-! Three starts. Equations (1), (3), (5), (6) and the signed-gap addendum.
The angular model identifies opposite directions. -/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGContrast

def g (x y z : ℝ) := y + z - 2*x

theorem contrasts (x y z : ℝ) :
    g x y z = -3*(x - (x+y+z)/3) ∧
    g x y z + g y z x + g z x y = 0 ∧
    g y z x - g x y z = 3*(x-y) ∧ g z x y - g x y z = 3*(x-z) := by
  unfold g
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem real_zeros (x y z : ℝ) :
    g x y z = 0 ∧ g y z x = 0 ∧ g z x y = 0 ↔ x = y ∧ y = z := by
  unfold g
  constructor
  · rintro ⟨h, h', h''⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    exact ⟨by ring, by ring, by ring⟩

theorem projection (x y z : ℝ) :
    g (g x y z) (g y z x) (g z x y) = -3 * g x y z := by
  unfold g
  ring

theorem product_geometry (a b : ℝ) :
    ((a+b)/2)^2 - ((a-b)/2)^2 = a*b ∧ (a+b)/2+(a-b)/2=a ∧ (a+b)/2-(a-b)/2=b :=
  ⟨MassShell.invariant a b, by ring, by ring⟩

theorem reciprocal_iff {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a*b = c*d ↔ ∃ r : ℝ, 0 < r ∧ c = r*a ∧ d = b/r := by
  constructor
  · intro h
    refine ⟨c/a, div_pos hc ha, ?_, ?_⟩
    · field_simp
    · field_simp
      linarith
  · rintro ⟨r,hr,rfl,rfl⟩
    field_simp

def readQ (a b s t : ℝ) := (a+s)*(b+t)

theorem translated (a b s t : ℝ) :
    readQ a b s t = a*b+s*t+(s+t)*((a+b)/2)+(t-s)*((a-b)/2) := by
  unfold readQ
  ring

theorem three_rays (s t : ℝ) :
    (readQ 9 121 s t = readQ 33 33 s t ↔ 11*s=3*t) ∧
    (readQ 121 9 s t = readQ 33 33 s t ↔ 11*t=3*s) ∧
    (readQ 9 121 s t = readQ 121 9 s t ↔ s=t) := by
  unfold readQ
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

theorem common_iff (s t : ℝ) :
    readQ 9 121 s t = readQ 33 33 s t ∧ readQ 121 9 s t = readQ 33 33 s t ↔
    s = 0 ∧ t = 0 := by
  rw [(three_rays s t).1, (three_rays s t).2.1]
  constructor
  · rintro ⟨h,h'⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem recover (a b s : ℝ) (hb : 0 < b) (hs : s ≠ 0) :
    (readQ a b s 0 - a*b)/s = b ∧ a*b/((readQ a b s 0 - a*b)/s) = a := by
  have e : (readQ a b s 0 - a*b)/s = b := by
    apply (div_eq_iff hs).2
    unfold readQ
    ring
  rw [e]
  exact ⟨rfl, by field_simp⟩

theorem interventions :
    (readQ 9 121 8 0, readQ 33 33 8 0, readQ 121 9 8 0) = (2057,1353,1161) ∧
    (readQ 9 121 8 8, readQ 33 33 8 8, readQ 121 9 8 8) = (2193,1681,2193) ∧
    (readQ 9 121 24 88, readQ 33 33 24 88, readQ 121 9 24 88) =
      (6897,6897,14065) := by norm_num [readQ]

theorem power_contrast (D K : ℝ) :
    (g (D-K) D (D+K), g D (D+K) (D-K), g (D+K) (D-K) D) = (3*K,0,-3*K) := by
  simp only [g, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem normalized_span {K k : ℝ} (hK : 0 < K) (hk : 2 < k) :
    let D := k*(k+1)*K
    (D+K-(D-K))/D = 2/(k*(k+1)) ∧ ((D+K-(D-K))/D = 1/6 ↔ k = 3) := by
  have hp : 0 < k := by linarith
  dsimp only
  have e : (k*(k+1)*K+K-(k*(k+1)*K-K))/(k*(k+1)*K) = 2/(k*(k+1)) := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  constructor
  · intro h
    field_simp at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (k-3)*(k+4) = 0 by nlinarith)).resolve_right
      (by linarith))
  · rintro rfl
    norm_num

theorem modular_zero {k K : ℕ} (hk : 2 < k) (hK : 0 < K) :
    k*K ∣ 3*K ↔ k=3 := by
  have aux : k*K ∣ 3*K ↔ k ∣ 3 := by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, Nat.eq_of_mul_eq_mul_right hK (by rw [hu]; ring)⟩
    · exact fun h => mul_dvd_mul_right h K
  rw [aux]
  exact ⟨fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega,
    fun h => h ▸ dvd_refl _⟩

theorem gap : (1:ℝ)/12 - (-1/12) = 1/6 ∧ (39-33:ℝ)/36 = 1/6 ∧
    (36-33:ℝ)/36 = 1/12 ∧ (39-36:ℝ)/36 = 1/12 := by norm_num

/-- A row of G vanishes modulo a half turn when twice its value is an integer. -/
def rowZero (x y z : ℝ) : Prop := ∃ n : ℤ, 2*g x y z = n

/-- Work with lifts realizing the shortest separation for this pair. -/
theorem axis_gap {x y z : ℝ} (hx : rowZero x y z) (hy : rowZero y z x)
    (hne : x ≠ y) (hs : |x-y| ≤ 1/4) : |x-y| = 1/6 := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  have h : ((m-n:ℤ):ℝ) = 6*(x-y) := by
    push_cast
    linarith [(contrasts x y z).2.2.1]
  have hlo : (-2 : ℝ) < ((m-n:ℤ):ℝ) := by linarith [(abs_le.mp hs).1]
  have hhi : ((m-n:ℤ):ℝ) < 2 := by linarith [(abs_le.mp hs).2]
  have hlo' : -2 < m-n := by exact_mod_cast hlo
  have hhi' : m-n < 2 := by exact_mod_cast hhi
  rcases (show m-n = -1 ∨ m-n = 0 ∨ m-n = 1 by omega) with e|e|e
  · rw [e] at h
    norm_num at h
    rw [abs_of_neg (by linarith : x-y < 0)]
    linarith
  · rw [e] at h
    norm_num at h
    exfalso
    apply hne
    linarith
  · rw [e] at h
    norm_num at h
    rw [abs_of_pos (by linarith : 0 < x-y)]
    linarith

theorem axis_triple (x : ℝ) :
    rowZero (x-1/6) x (x+1/6) ∧ rowZero x (x+1/6) (x-1/6) ∧
    rowZero (x+1/6) (x-1/6) x := by
  refine ⟨⟨1,?_⟩,⟨0,?_⟩,⟨-1,?_⟩⟩ <;> norm_num [g] <;> ring

def exponent (a b : ℕ) : ℤ := (a.factorization 3 : ℤ) - (b.factorization 3 : ℤ)

theorem exponent_mul {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    exponent (a*c) (b*d) = exponent a b + exponent c d := by
  simp only [exponent, Nat.factorization_mul ha hc, Nat.factorization_mul hb hd,
    Finsupp.add_apply, Nat.cast_add]
  ring

theorem exponent_rows : (exponent 9 121, exponent 33 33, exponent 121 9) = (2,0,-2) := by
  have e : (9:ℕ).factorization 3 = 2 := by
    rw [show (9:ℕ) = 3^2 by decide, Nat.factorization_pow]
    norm_num [Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
  have f : (121:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp [exponent,e,f]

theorem bridge : (exponent 9 121 % 3, exponent 33 33 % 3, exponent 121 9 % 3) =
    ((33-36:ℤ)/3%3,(36-36:ℤ)/3%3,(39-36:ℤ)/3%3) ∧
    ((1+3*exponent 9 121)%9,(1+3*exponent 33 33)%9,(1+3*exponent 121 9)%9) = (7,1,4) := by
  have eq := exponent_rows
  simp only [Prod.mk.injEq] at eq
  rw [eq.1,eq.2.1,eq.2.2]
  decide

theorem shift_mul (m n : ℤ) :
    (1+3*m)*(1+3*n) % 9 = (1+3*(m+n)) % 9 := by
  rw [show (1+3*m)*(1+3*n) = (1+3*(m+n))+9*(m*n) by ring]
  omega

theorem shift_injective (m n : ℤ) :
    (1+3*m)%9 = (1+3*n)%9 ↔ m%3 = n%3 := by omega

theorem no_square_143 {d h : ℕ} (hd : d ≠ 0) :
    h^2 ≠ 143*d^2 := by
  intro eq
  have r := congrArg (fun n : ℕ => n.factorization 11) eq
  have e : (143:ℕ).factorization 11 = 1 := by
    rw [show (143:ℕ)=11*13 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 11),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11 ∣ (13:ℕ))]
  simp only [Nat.factorization_mul (by decide : (143:ℕ) ≠ 0) (pow_ne_zero 2 hd),
    Finsupp.add_apply, e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at r
  omega

/-- The sign choices after cross multiplication of (a-b)/(a+b) = ±1/12. -/
theorem twelfth_obstruction {a b h : ℕ} (ha : 0 < a) (eq : h^2 = a*b)
    (ratio : 11*a = 13*b ∨ 13*a = 11*b) : False := by
  rcases ratio with e|e
  · let d := a/13
    have ea : a=13*d := by dsimp [d]; omega
    have eb : b=11*d := by omega
    apply no_square_143 (h:=h) (d:=d) (by omega)
    rw [eq,ea,eb]
    ring
  · let d := a/11
    have ea : a=11*d := by dsimp [d]; omega
    have eb : b=13*d := by omega
    apply no_square_143 (h:=h) (d:=d) (by omega)
    rw [eq,ea,eb]
    ring

theorem shift_tower (k n : ℕ) (j l : ℤ) :
    let K : ℤ := (k : ℤ)^(n+1)
    (1+K*j)*(1+K*l) = 1+K*(j+l)+(k:ℤ)*K*((k:ℤ)^n*j*l) := by
  dsimp only
  rw [pow_succ]
  ring

theorem three_readings :
    (g 65 33 65, g 33 65 65, g 65 65 33) = (-32,64,-32) ∧
    (g (-56) 0 56, g 0 56 (-56), g 56 (-56) 0) = (168,0,-168) ∧
    (g 33 36 39, g 36 39 33, g 39 33 36) = (9,0,-9) := by norm_num [g]

end TriOctagon.SRGContrast
