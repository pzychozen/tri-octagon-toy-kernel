module

public import TriOctagon.SRGEuler
public import Mathlib.Data.Int.GCD

/-! When is the first Euler height one more than the difference of the two radii? -/
@[expose] public section
namespace TriOctagon.SRGSuccessor
open TriOctagon.SRGHilbert TriOctagon.SRGEuler
variable {k n v u r : ℕ}

theorem small_inverse (hk : 3 ≤ k) (hv : 1<v) (small : 10*v ≤ k)
    (unit : v.Coprime k) (least : IsLeast (Candidates k) n) :
    4*n < (k^2+2)^2 := by
  obtain ⟨w,hw,ew⟩ := Nat.exists_mul_mod_eq_one_of_coprime unit (by omega)
  have big : 1 < w := by
    by_contra! le
    interval_cases w
    · simp at ew
    · rw [mul_one,Nat.mod_eq_of_lt (by omega : v < k)] at ew
      omega
  have mem : Member k (v*w) :=
    (member_mod (by omega : 1<k)).mpr (ew.trans (Nat.mod_eq_of_lt (by omega : 1<k)).symm)
  have a := least.2 (show v*(v+k)*(w*(w+k)) ∈ Candidates k from
    ⟨v,w,hv,by omega,big,hw,mem,rfl⟩)
  have lo : 100*(v*(v+k)) ≤ 11*k^2 := by
    have z := Nat.mul_le_mul small (show 10*(v+k) ≤ 11*k by omega)
    nlinarith
  have hi : w*(w+k) ≤ 2*k^2 := by nlinarith
  have t := Nat.mul_le_mul lo hi
  nlinarith only [t,a,Nat.zero_le (k^4),Nat.zero_le (k^2)]

theorem odd_descent (hn : 2≤n) (odd : n%2=1)
    (vbig : 1<v) (eq : n+v=4*u) (prod : u*u=1+n*v)
    (small : 10*u ≤ 3*n)
    (least : IsLeast (Candidates (2*n)) ((2*n^2+1)^2)) : False := by
  have h : u.Coprime n := Nat.Coprime.of_dvd_left (dvd_mul_right u u)
    (relprime (show Member n (u*u) from ⟨v,prod⟩))
  have c : (4*u).Coprime n :=
    Nat.Coprime.mul_left ((Nat.coprime_two_left.mpr (show Odd n from
      ⟨n/2,by omega⟩)).pow_left 2) h
  rw [←eq, Nat.coprime_self_add_left] at c
  have g : v.Coprime (2*n) :=
    Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ⟨v/2,by omega⟩) c
  have f := small_inverse (by omega) vbig (by omega) g least
  nlinarith

theorem even_descent (even : n%2=0)
    (ubig : 1<u) (eq : n+v=4*u) (prod : u*u=1+n*v)
    (small : 10*u ≤ 3*n)
    (least : IsLeast (Candidates (2*n)) ((2*n^2+1)^2)) : False := by
  have mem : Member (2*n) (u*u) := by
    have e : v=2*(v/2) := by omega
    refine ⟨v/2,?_⟩
    rw [prod,show 2*n*(v/2)=n*v by nlinarith [congrArg (fun z : ℕ => n*z) e]]
  have b := least.2 (show u*(u+2*n)*(u*(u+2*n)) ∈ Candidates (2*n) from
    ⟨u,u,ubig,by omega,ubig,by omega,mem,rfl⟩)
  have h : u*(u+2*n) < 2*n^2+1 := by nlinarith
  rw [sq] at b
  exact b.not_gt (Nat.mul_self_lt_mul_self h)

theorem balanced_minimum (hn : 2 ≤ n) (hr : 1<r)
    (eq : r*(r+2*n) = 2*n^2+1)
    (least : IsLeast (Candidates (2*n)) ((2*n^2+1)^2)) : n=4 := by
  have lt : r<n := by by_contra! z; nlinarith
  let u := n-r
  have sum : u+r=n := by unfold u;omega
  have poly : u*u + n*n = 1 + 4*u*n := by
    nlinarith [congrArg (fun z : ℕ => z*z) sum,congrArg (fun z : ℕ => z*n) sum]
  have hi : 10*u ≤ 3*n := by
    by_contra! big
    have lt' : 10*u < 37*n := by omega
    nlinarith
  have lo : n ≤ 4*u := by
    by_contra! s
    nlinarith
  let v := 4*u-n
  have e : n+v=4*u := by unfold v;omega
  have p : u*u=1+n*v := by nlinarith [congrArg (fun z : ℕ => z*n) e]
  by_cases hu : u=1
  · have z : v=0 := by nlinarith
    omega
  have hu' : 1<u := by omega
  by_cases he : n%2=0
  · exact False.elim (even_descent he hu' e p hi least)
  have vp : 0<v := by by_contra! z; nlinarith
  by_cases one : v=1
  · have u4 : u=4 := by nlinarith
    have n15 : n=15 := by omega
    rw [n15] at least
    have c : 7*(7+30)*(13*(13+30)) ∈ Candidates (2*15) :=
      ⟨7,13,by decide,by decide,by decide,by decide,⟨3,rfl⟩,rfl⟩
    have z := least.2 c
    norm_num at z
  exact False.elim (odd_descent hn (by omega) (by omega) e p hi least)

theorem summit (hn : 2 ≤ n)
    (least : IsLeast (Candidates (2*n)) ((2*n^2+1)^2)) : n = 4 := by
  let h := 2*n^2+1
  have p : Nonunit (2*n) h := ⟨by unfold h; nlinarith,n,by unfold h;ring⟩
  obtain ⟨x,y,hx,lx,hy,ly,m,e⟩ := least.1
  have t : (h,h) ∈ fiber (2*n) (Real.sqrt (↑((2*n^2+1)^2 : ℕ) : ℝ)) :=
    mem_pair.mpr ⟨p,p,by unfold h;ring⟩
  rw [first_over_fiber (by omega) least hx lx hy ly m e] at t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at t
  have neq : x*y < (x+2*n)*(y+2*n) := by nlinarith
  have diag : h=x*(y+2*n) ∧ h=(x+2*n)*y := by omega
  have xy : x=y := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<n)
    nlinarith [diag.1,diag.2]
  have E := diag.1
  rw [←xy] at E
  exact balanced_minimum hn hx E.symm least

theorem gap_plus_one (hk : 3≤k) (least : IsLeast {z | Over k z} n) :
    4*n=(k^2+2)^2 ↔ k=8 := by
  constructor
  · intro eq
    have even : 2∣k^2+2 := Nat.prime_two.dvd_of_dvd_pow (by
      rw [←eq]; exact ⟨2*n,by ring⟩ : 2 ∣ (k^2+2)^2)
    have dv := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_refl 2)).mpr even :
      2 ∣ k^2)
    obtain ⟨b,rfl⟩ := dv
    have en : n=(2*b^2+1)^2 := by nlinarith
    rw [en] at least
    have r := summit (by omega : 2 ≤ b)
      ((inverse_residue_minimum (by omega : 1 < 2*b)).mp least)
    omega
  · rintro rfl
    rw [least.unique first_over_eight]
    decide

theorem height_identity (hk : 3 ≤ k) (least : IsLeast {z | Over k z} n) :
    Real.sqrt (n : ℝ) = (k:ℝ)^2/2 + 1 ↔ k = 8 := by
  rw [←gap_plus_one hk least]
  constructor
  · intro h
    have g := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
    rw [h] at g
    have h' : 4*(n:ℝ)=((k:ℝ)^2+2)^2 := by nlinarith
    exact_mod_cast h'
  · intro h
    have g : 4*(n:ℝ)=((k:ℝ)^2+2)^2 := by exact_mod_cast h
    rw [show (n:ℝ)=((k:ℝ)^2/2+1)^2 by nlinarith, Real.sqrt_sq (by positivity)]

open TriOctagon.SRGShared
theorem first_gap (hk : 3 ≤ k) (least : IsLeast {z | Over k z} n) :
    ∃ a b c d : ℕ, (a,b) ∈ fiber k (Real.sqrt (n : ℝ)) ∧
      (c,d) ∈ fiber k (Real.sqrt (n : ℝ)) ∧
      radius a b - radius c d = (k:ℝ)^2/2 := by
  obtain ⟨x,y,hx,lx,hy,ly,m,e⟩ := ((inverse_residue_minimum (by omega : 1<k)).mp least).1
  have p := first_over_fiber (by omega) ((inverse_residue_minimum (by omega : 1<k)).mp least)
    hx lx hy ly m e
  rw [p]
  refine ⟨x*y,(x+k)*(y+k),x*(y+k),(x+k)*y,by simp,by simp,?_⟩
  unfold radius
  push_cast
  ring

theorem sum_33 {x y : ℕ} (hx : 1<x) (hy : 1<y) (p : x*y = 33) :
    x+y=14 := by
  by_contra! h
  have z : x≤5 ∨ y≤5 := by by_contra! g; nlinarith
  rcases z with h₁|h₁
  · interval_cases x <;> omega
  · interval_cases y <;> omega

theorem step_sixteen : IsLeast (Candidates 16) 16929 := by
  refine ⟨⟨3,11,by decide,by decide,by decide,by decide,⟨2,rfl⟩,rfl⟩,?_⟩
  rintro z ⟨x,y,hx,lx,hy,ly,⟨i,e⟩,rfl⟩
  rw [show x*(x+16)*(y*(y+16)) = x*y*(x*y+16*(x+y)+256) by ring]
  have big : 1<x*y := by nlinarith
  by_cases g : 49 ≤ x*y
  · have s : 14 ≤ x+y := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self (show x+y≤13 by omega),sq_nonneg ((x:ℤ)-y)]
    exact Nat.le_trans (by decide : 16929 ≤ 49*529) (Nat.mul_le_mul g (by omega))
  have t : i=1 ∨ i=2 := by omega
  rcases t with rfl|rfl
  · interval_cases x <;> omega
  · have s := sum_33 hx hy (by omega)
    rw [s,e]

theorem step_thirty_two : IsLeast (Candidates 32) 49665 := by
  refine ⟨⟨3,11,by decide,by decide,by decide,by decide,⟨1,rfl⟩,rfl⟩,?_⟩
  rintro z ⟨x,y,hx,lx,hy,ly,⟨i,e⟩,rfl⟩
  rw [show x*(x+32)*(y*(y+32)) = x*y*(x*y+32*(x+y)+1024) by ring]
  have big : 1<x*y := by nlinarith
  by_cases g : 65 ≤ x*y
  · exact Nat.le_trans (by decide : 49665 ≤ 65*1024) (Nat.mul_le_mul g (by omega))
  have t : i=1 := by omega
  have s := sum_33 hx hy (by omega)
  rw [s,e,t]

theorem three_eleven_iff (hk : 11<k) :
    Member k (3*11) ∧ IsLeast (Candidates k) (3*(3+k)*(11*(11+k))) ↔
    k=16 ∨ k=32 := by
  constructor
  · rintro ⟨⟨i,e⟩,_⟩
    have u : i ≤ 2 := by by_contra! h; nlinarith
    interval_cases i <;> norm_num at e <;> omega
  · rintro (rfl|rfl)
    · exact ⟨⟨2,rfl⟩,step_sixteen⟩
    · exact ⟨⟨1,rfl⟩,step_thirty_two⟩

end TriOctagon.SRGSuccessor
