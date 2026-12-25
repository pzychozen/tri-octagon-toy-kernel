module

public import TriOctagon.FiniteAngle

/-! Paper F (34),(53)–(56). Scale coordinates 2 and 4 by 1/√6.
All four linear operators then have rational entries for rational a, ε. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular

abbrev Z := ℝ × ℝ × ℝ × ℝ

def z₀ : Z := (1,0,0,0)
def z (a ε : ℝ) (n : ℕ) : Z :=
  let j := jet a ε n
  (j.A^4,k*j.A^2*j.X,j.X^2,k*(j.E+j.A*j.D))

def T (a ε : ℝ) (v : Z) : Z :=
  let r := a-2*ε
  (a^4*v.1, a^2*(r*v.2.1 - ε*v.1/6),
    r^2*v.2.2.1 - 2*r*ε*v.2.1 + ε^2*v.1/6,
    r*v.2.2.2 - ε*(v.2.2.1 + (1+2*a)*v.2.1/3 + a*v.1/18))

def L (a ε : ℝ) (v : Z) :=
  let r := a-2*ε
  (-ε^2*v.1/(36*a) + ε*(r-2*ε)*v.2.1/(6*a) + ε*(2*r-1)*v.2.2.1/(6*a) - ε*v.2.2.2 / a)

def Ps (v : Z) : Z := (-36*v.1,3*v.1/2-18*v.2.1,18*v.2.1,-3*v.2.1)
def Ls (v : Z) := 47*v.1/32 - 3*v.2.1/2

def R (a ε : ℝ) (v : Z) : Z :=
  let r := a-2*ε
  let p := v.1/(1-a^4)
  let q := (v.2.1-a^2*ε*p/6)/(1-a^2*r)
  let u := (v.2.2.1 - 2*r*ε*q+ε^2*p/6)/(1-r^2)
  (p,q,u,(v.2.2.2-ε*(u+(1+2*a)*q/3 + a*p/18))/(1-r))

def constantTerm (a ε : ℝ) := L a ε (R a ε z₀)
def slope (a ε : ℝ) :=
  let u := T a ε (R a ε z₀)
  Ls u + L a ε (R a ε (Ps u))

theorem z_initial (a ε : ℝ) : z a ε 0 = z₀ := by
  simp [z,z₀,jet,lift,init]

theorem system (a ε : ℝ) (n : ℕ) : z a ε (n+1) = T a ε (z a ε n) := by
  obtain ⟨hx,hd,he,_⟩ := recurrence a ε n
  have ha : (jet a ε (n+1)).A = a*(jet a ε n).A := by
    rw [(leading _ _ _).2,(leading _ _ _).2,pow_succ']
  simp only [z,T,hx,hd,he,ha,Prod.mk.injEq]
  refine ⟨by ring,?_,?_,?_⟩ <;> ring_nf <;> simp only [ksq] <;> ring

theorem increment {a : ℝ} (ha : a ≠ 0) (ε : ℝ) (n : ℕ) :
    κ a ε (n+1) - κ a ε n = L a ε (z a ε n) := by
  obtain ⟨hx,hd,_,hr⟩ := recurrence a ε n
  simp only [κ,K,(leading _ _ _).1,hx,hd,hr,L,z,(leading a ε n).2,pow_succ']
  field_simp
  ring_nf
  simp only [ksq]
  ring

structure Range (a ε : ℝ) : Prop where
  r0 : 0 < a-2*ε
  ra : a-2*ε < a
  a1 : a < 1

theorem range_bounds {a ε : ℝ} (h : Range a ε) :
    a^4 < 1 ∧ a^2*(a-2*ε) < 1 ∧ (a-2*ε)^2 < 1 ∧ a-2*ε < 1 := by
  have hp := h.r0.trans h.ra
  have hr := h.ra.trans h.a1
  refine ⟨pow_lt_one₀ hp.le h.a1 (by decide),?_,pow_lt_one₀ h.r0.le hr (by decide),hr⟩
  exact (mul_lt_of_lt_one_left h.r0 (pow_lt_one₀ hp.le h.a1 (by decide))).trans hr

theorem left_inverse {a ε : ℝ} (h : Range a ε) (v : Z) :
    R a ε (v - T a ε v) = v := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range_bounds h
  have hp : (v.1 - a^4*v.1)/(1-a^4) = v.1 :=
    (div_eq_iff (sub_pos.mpr h₁).ne').mpr (by ring)
  have hq : (v.2.1 - a^2*((a-2*ε)*v.2.1 - ε*v.1/6) - a^2*ε*v.1/6) /
      (1-a^2*(a-2*ε)) = v.2.1 :=
    (div_eq_iff (sub_pos.mpr h₂).ne').mpr (by ring)
  have hu : (v.2.2.1 - ((a-2*ε)^2*v.2.2.1 - 2*(a-2*ε)*ε*v.2.1 + ε^2*v.1/6) -
      2*(a-2*ε)*ε*v.2.1 + ε^2*v.1/6)/(1-(a-2*ε)^2) = v.2.2.1 :=
    (div_eq_iff (sub_pos.mpr h₃).ne').mpr (by ring)
  simp only [R,T,Prod.fst_sub,Prod.snd_sub,hp,hq,hu]
  congr 1
  congr 1
  congr 1
  exact (div_eq_iff (sub_pos.mpr h₄).ne').mpr (by ring)

theorem historical :
    constantTerm (2/5) (1/20) = 13375/1107936648 ∧
    slope (2/5) (1/20) = 34494041501/849664304944 ∧
    L (2/5) (1/20) z₀ = -1/5760 ∧ Ls (T (2/5) (1/20) z₀) = 99/2500 := by
  norm_num [constantTerm,slope,L,Ls,R,T,Ps,z₀]

end TriOctagon.Angular
