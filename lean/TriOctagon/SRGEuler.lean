module

public import TriOctagon.SRGFirstAtoms
public import TriOctagon.SRGFirstMarks
public import Mathlib.Data.Nat.ModEq

/-! Equality of the geometric and atomic stopping rules.
An atomic Euler coefficient counts permutation classes of atom lists. -/
@[expose] public section
namespace TriOctagon.SRGEuler
open TriOctagon.SRGHilbert TriOctagon.SRGClosest TriOctagon.SRGFirstAtoms
open TriOctagon.SRGShared TriOctagon.SRGFirstMarks

def Good (k : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, Atom k x

def Over (k n : ℕ) : Prop :=
  ∃ l r : List ℕ, Good k l ∧ Good k r ∧ l.prod = n ∧ r.prod = n ∧ ¬l.Perm r

variable {k n a b c d : ℕ} {l r : List ℕ} {h : ℝ}

theorem parts (g : Good k (a::l)) : Atom k a ∧ Good k l :=
  ⟨g a (by simp),fun x hx => g x (List.mem_cons_of_mem a hx)⟩

theorem nonempty_prod (g : Good k l) (ne : l ≠ []) : Nonunit k l.prod := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨p,q⟩ := parts g
    by_cases e : l=[]
    · simpa [e] using p.1
    have u := ih q e
    rw [List.prod_cons]
    exact ⟨by nlinarith [u.1,p.1.1],member_mul p.1.2 u.2⟩

theorem atom_list (g : Good k l) (p : Atom k l.prod) : l = [l.prod] := by
  cases l with
  | nil => have := p.1.1; simp at this
  | cons a l =>
    by_cases e : l=[]
    · simp [e]
    exact False.elim (p.2 a l.prod (parts g).1.1 (nonempty_prod (parts g).2 e)
      (List.prod_cons))

theorem sum_equal (prod : a*b=c*d) (sum : a+b=c+d) (ne : a≠c) :
    a=d ∧ b=c := by
  have e : a=d := by
    rcases lt_trichotomy a d with l|l|l
    · rcases lt_or_gt_of_ne ne with m|m <;> nlinarith
    · exact l
    · rcases lt_or_gt_of_ne ne with m|m <;> nlinarith
  omega

theorem mem_pair :
    (a,b) ∈ fiber k (Real.sqrt (n : ℝ)) ↔ Nonunit k a ∧ Nonunit k b ∧ a*b=n := by
  simp only [fiber,Set.mem_ofPred_eq]
  rw [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_inj]

theorem unique_below (first : IsLeast {z : ℝ | Shared k z} h)
    (g : Good k l) (j : Good k r) (eq : l.prod=r.prod)
    (lt : Real.sqrt (l.prod : ℝ) < h) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    by_cases f : r=[]
    · simp [f]
    have u := (nonempty_prod j f).1
    simp [← eq] at u
  | cons a l ih =>
    cases r with
    | nil =>
      have u := (nonempty_prod g (by simp)).1
      rw [eq] at u
      simp at u
    | cons c r =>
      obtain ⟨pa,gl⟩ := parts g
      obtain ⟨pc,jr⟩ := parts j
      by_cases hl : l=[]
      · subst l
        have e : Atom k (c::r).prod := by rw [←eq]; simpa using pa
        have w := atom_list j e
        rw [←eq] at w
        simpa using (congrArg (fun z => List.Perm [a] z) w).mpr (by simp)
      by_cases hr : r=[]
      · subst r
        have e : Atom k (a::l).prod := by rw [eq]; simpa using pc
        have w := atom_list g e
        rw [eq] at w
        simp at w
        exact False.elim (hl w.2)
      have pl := nonempty_prod gl hl
      have pr := nonempty_prod jr hr
      rw [List.prod_cons,List.prod_cons] at eq
      rw [List.prod_cons] at lt
      by_cases ac : a=c
      · subst c
        have sub : l.prod ≤ a*l.prod := by
          simpa using Nat.mul_le_mul_right l.prod pa.1.1.le
        exact (ih gl jr (Nat.eq_of_mul_eq_mul_left (by have := pa.1.1; omega) eq)
          ((Real.sqrt_le_sqrt (by exact_mod_cast sub)).trans_lt lt)).cons a
      have x := (mem_pair (n := a*l.prod)).2 ⟨pa.1,pl,rfl⟩
      have y := (mem_pair (n := a*l.prod)).2 ⟨pc.1,pr,eq.symm⟩
      rcases lt_trichotomy (a+l.prod) (c+r.prod) with gap|gap|gap
      · exact False.elim (lt.not_ge (first.2 ⟨_,_,_,_,x,y,gap⟩))
      · obtain ⟨u,v⟩ := sum_equal eq gap ac
        have z := atom_list gl (by rw [v]; exact pc)
        have w := atom_list jr (by rw [←u];exact pa)
        rw [v] at z
        rw [←u] at w
        rw [z,w]
        exact List.Perm.swap _ _ _
      · exact False.elim (lt.not_ge (first.2 ⟨_,_,_,_,y,x,gap⟩))

theorem lower (first : IsLeast {z : ℝ | Shared k z} h) (over : Over k n) :
    h ≤ Real.sqrt (n : ℝ) := by
  obtain ⟨l,r,g,j,e,f,bad⟩ := over
  by_contra! lt
  exact bad (unique_below first g j (e.trans f.symm) (by rwa [e]))

theorem pair_over (pa : Atom k a) (pb : Atom k b) (pc : Atom k c) (pd : Atom k d)
    (prod : a*b=c*d) (gap : a+b < c+d) : Over k (a*b) := by
  refine ⟨[a,b],[c,d],by simp [Good,pa,pb],by simp [Good,pc,pd],by simp,
    by simp [prod],?_⟩
  intro e
  have := e.sum_eq
  simp at this
  omega

theorem eight_over : Over 8 1089 :=
  pair_over (a := 33) (b := 33) (c := 9) (d := 121)
    (atoms_at_33 (by decide)) (atoms_at_33 (by decide))
    (atoms_at_33 (by decide)) (atoms_at_33 (by decide)) rfl (by decide)

theorem first_over_eight : IsLeast {n | Over 8 n} 1089 := by
  refine ⟨eight_over,?_⟩
  intro n hn
  have z := lower eight_least hn
  have u := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have v : (1089:ℝ) ≤ n := by nlinarith
  exact_mod_cast v

theorem only_two (g : Good 8 l) (prod : l.prod=1089) :
    l.Perm [9,121] ∨ l.Perm [33,33] := by
  cases l with
  | nil => simp at prod
  | cons a l =>
    obtain ⟨pa,gl⟩ := parts g
    rw [List.prod_cons] at prod
    have ne : l ≠ [] := by
      intro e
      simp [e] at prod
      subst a
      exact pa.2 9 121 (atoms_at_33 (by decide)).1 (atoms_at_33 (by decide)).1 rfl
    have p := (marks_iff a l.prod).mp ((fiber_nat 8 33 _ _).mpr
      ⟨pa.1,nonempty_prod gl ne,prod⟩)
    have e := atom_list gl (atoms_at_33 (by omega))
    rcases p with ⟨rfl,h₁⟩|⟨rfl,h₁⟩|⟨rfl,h₁⟩ <;> rw [h₁] at e <;> rw [e]
    · exact Or.inl (.refl _)
    · exact Or.inr (.refl _)
    · exact Or.inl (List.Perm.swap _ _ _)

theorem correction (x y : ℝ) :
    (1-x^2*y^2) = (1-x*y)*(1+x*y) := by ring

theorem normal_form (i j : ℕ) (x y : ℝ) :
    (x*y)^(2*i+j) = (x^2)^i*(y^2)^i*(x*y)^j := by
  rw [pow_add,pow_mul,mul_pow,mul_pow]

theorem prime_factor_atom (hk : 1 < k) (p : Atom k a) (f : k+1 ∣ a) :
    a = k+1 := by
  obtain ⟨t,rfl⟩ := f
  obtain ⟨j,e⟩ := p.1.2
  have ht : 0 < t := Nat.pos_of_mul_pos_left (by have := p.1.1; omega :
    0 < (k+1)*t)
  by_cases t1 : t=1
  · simp [t1]
  have tt : t≤j := by
    by_contra! g
    have := Nat.mul_lt_mul_of_pos_left g (by omega : 0<k)
    nlinarith
  have m : Member k t := by
    refine ⟨j-t,?_⟩
    rw [Nat.mul_sub]
    have eq : k*t+t = 1+k*j := by nlinarith
    omega
  exact False.elim (p.2 _ _ ⟨by omega,1,by ring⟩ ⟨by omega,m⟩ rfl)

theorem common_prime (hk : 1 < k) (pr : Nat.Prime (k+1))
    (g : Good k l) (f : k+1 ∣ l.prod) : k+1 ∈ l := by
  induction l with
  | nil =>
    have h := Nat.le_of_dvd (by decide : 0 < ([] : List ℕ).prod) f
    simp at h
    omega
  | cons a l ih =>
    rw [List.prod_cons,pr.dvd_mul] at f
    rcases f with h|h
    · simp [prime_factor_atom hk (parts g).1 h]
    · exact List.mem_cons_of_mem a (ih (parts g).2 h)

theorem prime_forbidden (hk : 1 < k) (pr : Nat.Prime (k+1))
    (first : IsLeast {z : ℝ | Shared k z} (Real.sqrt (n : ℝ)))
    (dv : k+1 ∣ n) : ¬Over k n := by
  rintro ⟨l,r,g,j,e,f,bad⟩
  have pl := List.perm_cons_erase (common_prime hk pr g (e.symm ▸ dv))
  have py := List.perm_cons_erase (common_prime hk pr j (f.symm ▸ dv))
  have vl := pl.prod_eq.symm.trans e
  have vy := py.prod_eq.symm.trans f
  rw [List.prod_cons] at vl vy
  have pos : 0 < n := by
    obtain ⟨a,b,_,_,x,_⟩ := first.1
    obtain ⟨u,v,rfl⟩ := mem_pair.mp x
    exact Nat.mul_pos (by have := u.1;omega) (by have := v.1;omega)
  have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<k+1) (vl.trans vy.symm)
  have small : (l.erase (k+1)).prod < n := by nlinarith
  apply bad
  apply pl.trans
  refine (List.Perm.cons _ (unique_below first ?_ ?_ eq ?_)).trans py.symm
  · exact fun x hx => g x (List.mem_of_mem_erase hx)
  · exact fun x hx => j x (List.mem_of_mem_erase hx)
  · exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast small)

theorem over_at_first_iff {u v : ℕ} (hk : 1 < k) (hc : Closest k u v) :
    Over k (firstSq k u v) ↔ ¬ Nat.Prime (k+1) := by
  have first := first_least hk hc
  constructor
  · exact fun h p => prime_forbidden hk p first (by unfold firstSq; exact dvd_mul_right _ _) h
  intro hp
  obtain ⟨a,b,c,d,x,y,gap⟩ := first.1
  obtain ⟨pa,pb⟩ := (pair_atoms_iff hk hc x).mpr hp
  obtain ⟨pc,pd⟩ := (pair_atoms_iff hk hc y).mpr hp
  have e := (mem_pair.mp x).2.2
  have f := (mem_pair.mp y).2.2
  exact e ▸ pair_over pa pb pc pd (e.trans f.symm) gap

theorem trade_size (r t k : ℕ) :
    (r*t)*((r+k)*(t+k)) = (r*(t+k))*((r+k)*t) ∧
    r*t + (r+k)*(t+k) = r*(t+k) + (r+k)*t + k^2 := by
  constructor <;> ring

theorem trade_lower {r t u v D w : ℕ}
    (a₁ : r ≤ D) (a₂ : r ≤ w) (b₁ : t ≤ u) (b₂ : t ≤ v)
    (gd : D+k ≤ w ∨ w+k ≤ D) (gu : u+k ≤ v ∨ v+k ≤ u) :
    r*(r+k)*(t*(t+k)) ≤ D*w*(u*v) := by
  apply Nat.mul_le_mul
  · rcases gd with h|h
    · exact Nat.mul_le_mul a₁ (by omega)
    · rw [mul_comm D w]
      exact Nat.mul_le_mul a₂ (by omega)
  · rcases gu with h|h
    · exact Nat.mul_le_mul b₁ (by omega)
    · rw [mul_comm u v]
      exact Nat.mul_le_mul b₂ (by omega)

/-! The inverse-residue formula. A candidate pair can occur in either order. -/
def Candidates (k : ℕ) : Set ℕ :=
  {n | ∃ r t : ℕ, 1 < r ∧ r < k ∧ 1 < t ∧ t < k ∧ Member k (r*t) ∧
    n = r*(r+k)*(t*(t+k))}

theorem member_mod (hk : 1 < k) : Member k a ↔ a ≡ 1 [MOD k] := by
  have e := Nat.mod_eq_of_lt hk
  change (∃ j : ℕ, a = 1+k*j) ↔ a%k=1%k
  rw [e]
  constructor
  · rintro ⟨j,rfl⟩
    simp [e]
  · intro h
    exact ⟨a/k,by rw [←h]; exact (Nat.mod_add_div a k).symm⟩

theorem relprime (ma : Member k a) : a.Coprime k := by
  obtain ⟨i,rfl⟩ := ma
  rw [mul_comm k, Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem forbidden_gcd {y z x : ℕ} (hy : 0 < y) (u : y < k)
    (p : z.Coprime k) (atom : Atom k x) (d : x ∣ y*z) :
    ¬ x ∣ y*(z+k) := by
  intro f
  have dv := Nat.dvd_gcd d f
  rw [Nat.gcd_mul_left,(Nat.coprime_self_add_right.mpr p).gcd_eq_one,mul_one] at dv
  have := Nat.le_of_dvd hy dv
  have := nonunit_bound atom.1
  omega

theorem divides_prod (h : a ∈ l) : a ∣ l.prod := by
  rw [(List.perm_cons_erase h).prod_eq,List.prod_cons]
  exact dvd_mul_right _ _

theorem candidate_over (hk : 1 < k) (cand : n ∈ Candidates k) : Over k n := by
  obtain ⟨y,z,hy,ly,hz,lz,m,rfl⟩ := cand
  have e : y+k ≡ y [MOD k] := Nat.add_mod_right _ _
  have f : z+k ≡ z [MOD k] := Nat.add_mod_right _ _
  have t := (member_mod hk).mp m
  obtain ⟨A,ea,ga⟩ := atomicity k (y*z) ⟨by nlinarith,m⟩
  obtain ⟨B,eb,gb⟩ := atomicity k ((y+k)*(z+k)) ⟨by nlinarith,
    (member_mod hk).mpr ((e.mul f).trans t)⟩
  obtain ⟨C,ec,gc⟩ := atomicity k (y*(z+k)) ⟨by nlinarith,
    (member_mod hk).mpr ((f.mul_left y).trans t)⟩
  obtain ⟨D,ed,gd⟩ := atomicity k ((y+k)*z) ⟨by nlinarith,
    (member_mod hk).mpr ((e.mul_right z).trans t)⟩
  refine ⟨A++B,C++D,?_,?_,?_,?_,?_⟩
  · exact fun x h => (List.mem_append.mp h).elim (ga x) (gb x)
  · exact fun x h => (List.mem_append.mp h).elim (gc x) (gd x)
  · rw [List.prod_append,ea,eb];ring
  · rw [List.prod_append,ec,ed];ring
  intro same
  have ne : A≠[] := by intro h; rw [h,List.prod_nil] at ea; nlinarith
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A ne
  have dd := divides_prod hx
  rw [ea] at dd
  have hi := same.mem_iff.mp (List.mem_append.mpr (Or.inl hx))
  rcases List.mem_append.mp hi with p|p
  · have r := divides_prod p
    rw [ec] at r
    exact forbidden_gcd (by omega) ly ((relprime m).of_dvd_left (dvd_mul_left z y))
      (ga x hx) dd r
  · have r := divides_prod p
    rw [ed,mul_comm] at r
    rw [mul_comm] at dd
    exact forbidden_gcd (by omega) lz ((relprime m).of_dvd_left (dvd_mul_right y z))
      (ga x hx) dd r

theorem prime_in_list {p : ℕ} (pr : Nat.Prime p) (f : p ∣ l.prod) :
    ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil =>
    simp at f
    exact False.elim (pr.ne_one f)
  | cons a l ih =>
    rw [List.prod_cons,pr.dvd_mul] at f
    rcases f with h|h
    · exact ⟨a,by simp,h⟩
    obtain ⟨x,hx,dv⟩ := ih h
    exact ⟨x,List.mem_cons_of_mem _ hx,dv⟩

theorem class_gap (eq : a ≡ b [MOD k]) (ne : a ≠ b) :
    a+k ≤ b ∨ b+k ≤ a := by
  by_contra! e
  exact ne (le_antisymm (eq.le_of_lt_add e.2) (eq.symm.le_of_lt_add e.1))

theorem least_residue {x y : ℕ} (hk : 1 < k) (hx : 1 < x) (hy : 1 < y)
    (p : Atom k (x*y)) : 1 < x%k := by
  have m := (member_mod hk).mp p.1.2
  by_contra! l
  rcases (show x%k=0 ∨ x%k=1 by omega) with h|h
  · change (x*y)%k=1%k at m
    rw [Nat.mul_mod,h,zero_mul,Nat.zero_mod,Nat.mod_eq_of_lt hk] at m
    contradiction
  have t : x ≡ 1 [MOD k] := h.trans (Nat.mod_eq_of_lt hk).symm
  have u := (t.mul_right y).symm.trans m
  rw [one_mul] at u
  exact p.2 _ _ ⟨hx,(member_mod hk).mpr t⟩ ⟨hy,(member_mod hk).mpr u⟩ rfl

theorem strict_factor (hk : 1 < k) (pa : Atom k a) (pb : Atom k b)
    (ne : a ≠ b) : ¬a∣b := by
  rintro ⟨m,rfl⟩
  have pm : 0 < m := Nat.pos_of_mul_pos_left (by have := pb.1.1;omega : 0 < a*m)
  have f : m ≠ 1 := by rintro rfl; simp at ne
  have eq := (((member_mod hk).mp pa.1.2).mul_right m).symm.trans
    ((member_mod hk).mp pb.1.2)
  rw [one_mul] at eq
  exact pb.2 a m pa.1 ⟨by omega,(member_mod hk).mpr eq⟩ rfl

theorem product_member (g : Good k l) : Member k l.prod := by
  by_cases h : l=[]
  · subst l
    exact ⟨0,by simp⟩
  exact (nonempty_prod g h).2

theorem corner_lower {D u v : ℕ} (hk : 1 < k) (big : 1<D) (cp : u.Coprime v)
    (g : Good k (D*u::l)) (j : Good k (D*v::r))
    (e : D*u*l.prod = n) (f : D*v*r.prod = n)
    (ne : D*u ≠ D*v) (bad : ¬(D*u::l).Perm (D*v::r)) :
    ∃ m ∈ Candidates k, m ≤ n := by
  obtain ⟨pa,gl⟩ := parts g
  obtain ⟨pb,gr⟩ := parts j
  have pu : 1<u := by
    have hu := Nat.pos_of_mul_pos_left (show 0<D*u by have := pa.1.1; omega)
    by_contra! w
    have dv : D*u ∣ D*v := by rw [show u=1 by omega,mul_one];exact dvd_mul_right _ _
    exact strict_factor hk pa pb ne dv
  have pv : 1<v := by
    have hv := Nat.pos_of_mul_pos_left (show 0<D*v by have := pb.1.1; omega)
    by_contra! w
    have dv : D*v ∣ D*u := by rw [show v=1 by omega,mul_one];exact dvd_mul_right _ _
    exact strict_factor hk pb pa ne.symm dv
  have prod := e.trans f.symm
  rw [mul_assoc,mul_assoc D v] at prod
  have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<D) prod
  obtain ⟨w,ew⟩ := cp.symm.dvd_of_dvd_mul_left (show v ∣ u*l.prod by rw [eq];exact dvd_mul_right _ _)
  have fw : r.prod = u*w := by
    rw [ew,← mul_assoc,mul_comm u v,mul_assoc] at eq
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0<v) eq).symm
  have hn : D≠w := by
    rintro rfl
    rw [mul_comm] at ew fw
    have x := atom_list gl (by rw [ew];exact pb)
    have y := atom_list gr (by rw [fw];exact pa)
    rw [ew] at x
    rw [fw] at y
    apply bad
    rw [x,y]
    exact List.Perm.swap _ _ _
  have ht := (member_mod hk).mp pa.1.2
  have hs := (member_mod hk).mp pb.1.2
  have cc : k.Coprime D :=
    ((relprime pa.1.2).of_dvd_left (dvd_mul_right _ _)).symm
  have cu : k.Coprime u :=
    ((relprime pa.1.2).of_dvd_left (dvd_mul_left _ _)).symm
  have hu : u ≡ v [MOD k] := Nat.ModEq.cancel_left_of_coprime cc (ht.trans hs.symm)
  have hR := (member_mod hk).mp (product_member gr)
  rw [fw] at hR
  have hw : D ≡ w [MOD k] := by
    rw [mul_comm] at hR
    exact Nat.ModEq.cancel_right_of_coprime cu (ht.trans hR.symm)
  have lowD := least_residue hk big pu pa
  have lowu := least_residue hk pu big (show Atom k (u*D) by rw [mul_comm];exact pa)
  have hdu := ((Nat.mod_modEq D k).mul (Nat.mod_modEq u k)).trans ht
  have dw : D%k ≤ w := le_trans (le_of_eq hw) (Nat.mod_le w k)
  have uv : u%k ≤ v := le_trans (le_of_eq hu) (Nat.mod_le v k)
  refine ⟨_,⟨D%k,u%k,lowD,Nat.mod_lt _ (by omega),lowu,Nat.mod_lt _ (by omega),
    (member_mod hk).mpr hdu,rfl⟩,?_⟩
  have low := trade_lower (Nat.mod_le D k) dw (Nat.mod_le u k) uv
    (class_gap hw hn) (class_gap hu (fun h => ne (by rw [h])))
  rw [←e,ew]
  exact low.trans_eq (by ring)

theorem first_lower (hk : 1<k) (least : IsLeast {z | Over k z} n) :
    ∃ m ∈ Candidates k, m ≤ n := by
  obtain ⟨l,r,g,j,e,f,bad⟩ := least.1
  have ne : l≠[] := by
    intro eq
    subst l
    by_cases u : r=[]
    · subst r;exact bad (.refl _)
    have h := (nonempty_prod j u).1
    rw [f,←e,List.prod_nil] at h
    omega
  have gt := (nonempty_prod g ne).1
  rw [e] at gt
  obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd gt.ne'
  obtain ⟨x,xl,px⟩ := prime_in_list pr (show p ∣ l.prod by rwa [e])
  obtain ⟨y,yr,py⟩ := prime_in_list pr (show p ∣ r.prod by rwa [f])
  have xl' := List.perm_cons_erase xl
  have yr' := List.perm_cons_erase yr
  have G : Good k (x :: l.erase x) := fun t ht => g t (xl'.mem_iff.mpr ht)
  have J : Good k (y :: r.erase y) := fun t ht => j t (yr'.mem_iff.mpr ht)
  have E := xl'.prod_eq.symm.trans e
  have F := yr'.prod_eq.symm.trans f
  rw [List.prod_cons] at E F
  have z : ¬(x::l.erase x).Perm (y::r.erase y) :=
    fun perm => bad (xl'.trans (perm.trans yr'.symm))
  have distinct : x≠y := by
    intro xy
    subst y
    have gtX := (g x xl).1.1
    have less : (l.erase x).prod < n := by nlinarith
    have eq := Nat.eq_of_mul_eq_mul_left (by omega : 0<x) (E.trans F.symm)
    exact less.not_ge (least.2 ⟨l.erase x,r.erase x,(parts G).2,(parts J).2,rfl,
      eq.symm,fun w => z (w.cons x)⟩)
  have pos := Nat.gcd_pos_of_pos_left y (by have := (g x xl).1.1;omega : 0<x)
  have big := lt_of_lt_of_le pr.one_lt (Nat.le_of_dvd pos (Nat.dvd_gcd px py))
  have ex := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  apply corner_lower (l := l.erase x) (r := r.erase y) hk big (Nat.coprime_div_gcd_div_gcd pos)
  · rwa [ex]
  · rwa [ey]
  · rwa [ex]
  · rwa [ey]
  · rwa [ex,ey]
  · rwa [ex,ey]

theorem inverse_residue_minimum (hk : 1<k) :
    IsLeast {z | Over k z} n ↔ IsLeast (Candidates k) n := by
  classical
  constructor
  · intro h
    obtain ⟨m,hm,le⟩ := first_lower hk h
    have e := le_antisymm le (h.2 (candidate_over hk hm))
    exact ⟨e ▸ hm,fun _ h' => h.2 (candidate_over hk h')⟩
  intro h
  have over := candidate_over hk h.1
  have ex : ∃ m, Over k m := ⟨n,over⟩
  have f : IsLeast {z | Over k z} (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hz => Nat.find_min' ex hz⟩
  obtain ⟨m,hm,le⟩ := first_lower hk f
  exact ⟨over,fun _ hz => (h.2 hm).trans (le.trans (f.2 hz))⟩

theorem exists_first (hk : 3 ≤ k) :
    ∃ m, IsLeast {z | Over k z} m ∧ IsLeast (Candidates k) m := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have ex : ∃ m, m ∈ Candidates (3+j) :=
    ⟨_,2+j,2+j,by omega,by omega,by omega,by omega,⟨1+j,by ring⟩,rfl⟩
  have h : IsLeast (Candidates (3+j)) (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hz => Nat.find_min' ex hz⟩
  exact ⟨_,(inverse_residue_minimum (by omega : 1 < 3+j)).mpr h,h⟩

theorem first_shared_agrees {u v : ℕ} (hk : 1 < k) (hc : Closest k u v) :
    IsLeast {z | Over k z} (firstSq k u v) ↔ ¬Nat.Prime (k+1) := by
  constructor
  · exact fun e => (over_at_first_iff hk hc).mp e.1
  intro hp
  refine ⟨(over_at_first_iff hk hc).mpr hp,?_⟩
  intro z hz
  have h := lower (first_least hk hc) hz
  by_contra! bad
  exact h.not_gt (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast bad))




/-! At a least overcount, every split lies on one of two circles.
We compare any split with the two atomic witnesses from the inverse pair. -/

private theorem atom_quotient (hk : 1 < k) (ha : Atom k (a*b))
    (hc : Nonunit k a) : b = 1 := by
  have pos := Nat.pos_of_mul_pos_left (show 0 < a*b by have := ha.1.1; omega)
  by_contra h
  have t := (((member_mod hk).mp hc.2).mul_right b).symm.trans
    ((member_mod hk).mp ha.1.2)
  rw [one_mul] at t
  exact ha.2 a b hc ⟨by omega,(member_mod hk).mpr t⟩ rfl

private theorem corner_gap {x y z : ℕ} (hm : 1 < z) (hx : z ≤ x) (hy : z ≤ y)
    (hg : x+k ≤ y ∨ y+k ≤ x) :
    z*(z+k) ≤ x*y ∧ (x*y ≤ z*(z+k) → x+k = y ∨ y+k = x) := by
  rcases hg with e|e
  · refine ⟨Nat.mul_le_mul hx (by omega),?_⟩
    intro le
    left
    by_contra w
    exact le.not_gt ((Nat.mul_le_mul_right _ hx).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega : z+k < y) (by omega : 0 < x)))
  · rw [mul_comm x y]
    refine ⟨Nat.mul_le_mul hy (by omega),?_⟩
    intro le
    right
    by_contra w
    exact le.not_gt ((Nat.mul_le_mul_right _ hy).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by omega : z+k < x) (by omega : 0 < y)))

private theorem corner_exact {D u v w : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (ha : Atom k (D*u)) (hb : Atom k (v*w))
    (hc : Nonunit k (D*v)) (hd : Nonunit k (u*w))
    (hp : D*u*(v*w) = n)
    (ne : D*u+v*w ≠ D*v+u*w) :
    D*u+v*w+k^2 = D*v+u*w ∨ D*v+u*w+k^2 = D*u+v*w := by
  have dn : D ≠ w := by intro h; apply ne; rw [h]; ring
  have un : u ≠ v := by intro h; apply ne; rw [h]
  have big : 1 < D := by
    have pos := Nat.pos_of_mul_pos_right (show 0 < D*u by have := ha.1.1; omega)
    by_contra! e
    have l : D = 1 := by omega
    rw [l,one_mul] at hc
    exact dn (l.trans (atom_quotient hk hb hc).symm)
  have pu : 1 < u := by
    have pos := Nat.pos_of_mul_pos_left (show 0 < D*u by have := ha.1.1; omega)
    by_contra! e
    have l : u = 1 := by omega
    rw [l,one_mul] at hd
    rw [mul_comm] at hb
    exact un (l.trans (atom_quotient hk hb hd).symm)
  have ht := (member_mod hk).mp ha.1.2
  have hs := (member_mod hk).mp hc.2
  have cc : k.Coprime D :=
    ((relprime ha.1.2).of_dvd_left (dvd_mul_right _ _)).symm
  have cu : k.Coprime u :=
    ((relprime ha.1.2).of_dvd_left (dvd_mul_left _ _)).symm
  have hu : u ≡ v [MOD k] := Nat.ModEq.cancel_left_of_coprime cc (ht.trans hs.symm)
  have hR := (member_mod hk).mp hd.2
  rw [mul_comm] at hR
  have hw : D ≡ w [MOD k] := Nat.ModEq.cancel_right_of_coprime cu (ht.trans hR.symm)
  have lowD := least_residue hk big pu ha
  have lowu := least_residue hk pu big (show Atom k (u*D) by rw [mul_comm];exact ha)
  have hdu := ((Nat.mod_modEq D k).mul (Nat.mod_modEq u k)).trans ht
  have dw : D%k ≤ w := le_trans (le_of_eq hw) (Nat.mod_le w k)
  have uv : u%k ≤ v := le_trans (le_of_eq hu) (Nat.mod_le v k)
  have top : D*w*(u*v) ≤ (D%k)*(D%k+k)*((u%k)*(u%k+k)) := by
    rw [show D*w*(u*v)=n by rw [←hp]; ring]
    exact least.2 ⟨_,_,lowD,Nat.mod_lt _ (by omega),lowu,Nat.mod_lt _ (by omega),
      (member_mod hk).mpr hdu,rfl⟩
  obtain ⟨ld,fd⟩ := corner_gap lowD (Nat.mod_le D k) dw (class_gap hw dn)
  obtain ⟨lu,fu⟩ := corner_gap lowu (Nat.mod_le u k) uv (class_gap hu un)
  have dgap := fd (by
    by_contra! l
    exact top.not_gt ((Nat.mul_lt_mul_of_pos_right l
      (by have := lowu; positivity)).trans_le (Nat.mul_le_mul_left _ lu)))
  have ugap := fu (by
    by_contra! l
    exact top.not_gt ((Nat.mul_lt_mul_of_pos_left l
      (by have := lowD; positivity)).trans_le (Nat.mul_le_mul_right _ ld)))
  rcases dgap with p|p <;> rcases ugap with q|q
  · right; rw [←p,←q]; ring
  · left; rw [←p,←q]; ring
  · left; rw [←p,←q]; ring
  · right; rw [←p,←q]; ring


/-- Comparing any split of a first overcount with an atomic one leaves
only equality or one diameter spacing. No atomicity of c,d is assumed. -/
theorem atomic_spacing (hk : 1 < k) (least : IsLeast (Candidates k) n)
    (ha : Atom k a) (hb : Atom k b) (hp : a*b=n)
    (hc : Nonunit k c) (hd : Nonunit k d) (hq : c*d=n)
    (ne : a+b ≠ c+d) : a+b+k^2 = c+d ∨ c+d+k^2 = a+b := by
  have pos := Nat.gcd_pos_of_pos_left c (by have := ha.1.1;omega : 0<a)
  have ex := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have ey := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  let D := Nat.gcd a c
  let u := a / D
  let v := c / D
  have cp : u.Coprime v := Nat.coprime_div_gcd_div_gcd pos
  have dx : D*u = a := ex
  have dy : D*v = c := ey
  have eq : u*b = v*d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < D from pos)
    rw [←mul_assoc,←mul_assoc,dx,dy,hp,hq]
  obtain ⟨w,ew⟩ := cp.symm.dvd_of_dvd_mul_left (show v ∣ u*b by rw [eq];exact dvd_mul_right _ _)
  have pv : 0 < v := Nat.pos_of_mul_pos_left (show 0 < D*v by rw [dy];have := hc.1;omega)
  have fw : d = u*w := by
    rw [ew,← mul_assoc,mul_comm u v,mul_assoc] at eq
    exact (Nat.eq_of_mul_eq_mul_left pv eq).symm
  rw [←dx,←dy,ew,fw] at ne ⊢
  exact corner_exact hk least (by rwa [dx]) (by rwa [←ew]) (by rwa [dy]) (by rwa [←fw])
    (by rwa [dx,←ew]) ne

private theorem corner_nodvd {x : ℕ} (hx : 1 < x) (lt : x < 2*k)
    (ne : x ≠ k+1) : ¬ k+1 ∣ x := by
  rintro ⟨y,rfl⟩
  have fy : 2 ≤ y := by
    by_contra! hy
    interval_cases y <;> simp_all
  have := Nat.mul_le_mul_left (k+1) fy
  omega

private theorem side_floor (hy : Nonunit k a) (ne : ¬ k+1 ∣ a) : 2*k+1 ≤ a := by
  obtain ⟨lt,i,rfl⟩ := hy
  have big : 2 ≤ i := by
    by_contra! e
    interval_cases i
    · simp at lt
    · simp [add_comm] at ne
  have := Nat.mul_le_mul_left k big
  omega

private theorem atomic_when_prime (pr : Nat.Prime (k+1)) (nc : Nonunit k c)
    (ha : a < 2*k) (hb : b < 2*k)
    (da : ¬ k+1 ∣ a) (db : ¬ k+1 ∣ b) (eq : c=a*b) : Atom k c := by
  refine ⟨nc,?_⟩
  intro u v hu hv f
  have t : ¬ k+1 ∣ u*v := by rw [←f,eq,pr.dvd_mul]; exact not_or.mpr ⟨da,db⟩
  have lu := side_floor hu (fun h => t (dvd_mul_of_dvd_left h _))
  have lv := side_floor hv (fun h => t (dvd_mul_of_dvd_right h _))
  have le := Nat.mul_le_mul lu lv
  have ab := Nat.mul_le_mul ha.le hb.le
  rw [←f,eq] at le
  nlinarith

private theorem trade_atoms {x y : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) :
    Atom k (x*y) ∧ Atom k ((x+k)*(y+k)) ∧ Atom k (x*(y+k)) ∧ Atom k ((x+k)*y) := by
  have f : x+k ≡ x [MOD k] := Nat.add_mod_right _ _
  have g : y+k ≡ y [MOD k] := Nat.add_mod_right _ _
  have t := (member_mod hk).mp m
  have a₁ : Nonunit k (x*y) := ⟨by nlinarith,m⟩
  have b₁ : Nonunit k ((x+k)*(y+k)) := ⟨by nlinarith,(member_mod hk).mpr ((f.mul g).trans t)⟩
  have a₂ : Nonunit k (x*(y+k)) := ⟨by nlinarith,(member_mod hk).mpr ((g.mul_left x).trans t)⟩
  have b₂ : Nonunit k ((x+k)*y) := ⟨by nlinarith,(member_mod hk).mpr ((f.mul_right y).trans t)⟩
  by_cases pr : Nat.Prime (k+1)
  · have dx := corner_nodvd (k := k) hx (by omega) (by omega)
    have dy := corner_nodvd (k := k) hy (by omega) (by omega)
    have ex := corner_nodvd (k := k) (show 1 < x+k by omega) (by omega) (by omega)
    have ey := corner_nodvd (k := k) (show 1 < y+k by omega) (by omega) (by omega)
    exact ⟨atomic_when_prime pr a₁ (by omega) (by omega) dx dy rfl,
      atomic_when_prime pr b₁ (by omega) (by omega) ex ey rfl,
      atomic_when_prime pr a₂ (by omega) (by omega) dx ey rfl,
      atomic_when_prime pr b₂ (by omega) (by omega) ex dy rfl⟩
  obtain ⟨u,v,hc⟩ := exists_closest k
  have le := (inverse_residue_minimum hk).mpr least
  have eq := le.unique ((first_shared_agrees hk hc).mpr pr)
  have p₁ := (pair_atoms_iff hk hc ((mem_pair (n := firstSq k u v)).mpr
    ⟨a₁,b₁,by rw [←eq,e];ring⟩)).mpr pr
  have p₂ := (pair_atoms_iff hk hc ((mem_pair (n := firstSq k u v)).mpr
    ⟨a₂,b₂,by rw [←eq,e];ring⟩)).mpr pr
  exact ⟨p₁.1,p₁.2,p₂⟩


/-- Even a split whose factors have not been assumed atomic has to lie
on one of the two trade circles. -/
private theorem cover_circles (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (ha : Atom k a) (hb : Atom k b) (hc : Atom k c) (hd : Atom k d)
    (hp : a*b = n) (hq : c*d = n) (gap : a+b=c+d+k^2) :
    fiber k (Real.sqrt (n : ℝ)) = {(a,b),(b,a),(c,d),(d,c)} := by
  ext ⟨s,t⟩
  rw [mem_pair]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨hs,ht,e⟩
    have h : s+t=a+b ∨ s+t=c+d := by
      by_contra! w
      have u := atomic_spacing hk least ha hb hp hs ht e (Ne.symm w.1)
      have v := atomic_spacing hk least hc hd hq hs ht e (Ne.symm w.2)
      have : 0 < k^2 := by positivity
      omega
    rcases h with h|h
    · rcases pair_unique h (e.trans hp.symm) with u|u
      · exact Or.inl u
      · exact Or.inr (Or.inl u)
    · exact Or.inr (Or.inr (pair_unique h (e.trans hq.symm)))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨ha.1,hb.1,hp⟩
    · exact ⟨hb.1,ha.1,(mul_comm _ _).trans hp⟩
    · exact ⟨hc.1,hd.1,hq⟩
    · exact ⟨hd.1,hc.1,(mul_comm _ _).trans hq⟩

/-- The complete ordered fibre for every minimizing inverse pair. -/
theorem first_over_fiber {x y : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) :
    fiber k (Real.sqrt (n : ℝ)) =
      {(x*y,(x+k)*(y+k)),((x+k)*(y+k),x*y),
       (x*(y+k),(x+k)*y),((x+k)*y,x*(y+k))} := by
  obtain ⟨ha,hb,hc,hd⟩ := trade_atoms hk least hx lx hy ly m e
  exact cover_circles hk least ha hb hc hd (by rw [e];ring) (by rw [e];ring)
    (trade_size x y k).2

/-- Number of ordered starts. The shorter and longer outer sides are
distinct, while an inner summit occurs exactly for a self-inverse residue. -/
theorem first_over_count {x y : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) :
    (fiber k (Real.sqrt (n : ℝ))).ncard = if x=y then 3 else 4 := by
  rw [first_over_fiber hk least hx lx hy ly m e]
  have lu : x*y < x*(y+k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have lv : x*y < (x+k)*y := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have gu : x*(y+k) < (x+k)*(y+k) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have gv : (x+k)*y < (x+k)*(y+k) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  split
  · next h =>
    have hxy : x*(y+k)=(x+k)*y := by rw [h];ring
    rw [hxy, Set.insert_eq_of_mem (Set.mem_singleton _)]
    refine Set.ncard_eq_three.2 ⟨_,_,_,?_,?_,?_,rfl⟩ <;>
      simp only [ne_eq,Prod.mk.injEq] <;> omega
  · next h =>
    have ne : x*(y+k) ≠ (x+k)*y := by
      intro eq
      apply h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by nlinarith)
    refine Set.ncard_eq_four.2 ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,rfl⟩ <;>
      simp only [ne_eq,Prod.mk.injEq] <;> omega

/-- The first duplicated atom coefficient has exactly two geometric radii
for every k ≥ 3, even when the first geometric collision is strictly earlier. -/
theorem first_over_two_radii (hk : 3 ≤ k) (least : IsLeast {z | Over k z} n) :
    ((fun p : ℕ × ℕ => radius p.1 p.2) '' fiber k (Real.sqrt (n : ℝ))).ncard = 2 := by
  have h : 1 < k := by omega
  have L := (inverse_residue_minimum h).mp least
  obtain ⟨x,y,hx,lx,hy,ly,m,e⟩ := L.1
  rw [first_over_fiber h L hx lx hy ly m e]
  have z : radius (x*(y+k)) ((x+k)*y) < radius (x*y) ((x+k)*(y+k)) :=
    radius_lt.mpr (by
      have := (trade_size x y k).2
      have hk2 : 0 < k^2 := by positivity
      omega)
  have sym (i j : ℕ) : radius j i = radius i j := by unfold radius; rw [add_comm]
  simp only [Set.image_insert_eq, Set.image_singleton,
    sym (x*y) ((x+k)*(y+k)),sym (x*(y+k)) ((x+k)*y), Set.insert_idem]
  exact Set.ncard_eq_two.mpr ⟨_,_,z.ne',by rw [Set.insert_eq_of_mem (Set.mem_singleton _)]⟩



private theorem corner_minimum {x y s t : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k)))
    (pair : (s,t) ∈ fiber k (Real.sqrt (n : ℝ))) : x*y ≤ s := by
  rw [first_over_fiber hk least hx lx hy ly m e] at pair
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at pair
  have lu : x*y ≤ x*(y+k) := Nat.mul_le_mul_left _ (by omega)
  have lv : x*y ≤ (x+k)*y := Nat.mul_le_mul_right _ (by omega)
  have gu : x*y ≤ (x+k)*(y+k) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Different minimum entries cannot tie except by reversing residues. -/
theorem inverse_pair_unique {x y u v : ℕ} (hk : 1 < k)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k)))
    (hu : 1 < u) (lu : u < k) (hv : 1 < v) (lv : v < k)
    (p : Member k (u*v)) (f : n = u*(u+k)*(v*(v+k))) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have xy : (x*y,(x+k)*(y+k)) ∈ fiber k (Real.sqrt (n : ℝ)) := by
    rw [first_over_fiber hk least hx lx hy ly m e]
    exact Set.mem_insert _ _
  have uv : (u*v,(u+k)*(v+k)) ∈ fiber k (Real.sqrt (n : ℝ)) := by
    rw [first_over_fiber hk least hu lu hv lv p f]
    exact Set.mem_insert _ _
  have short := le_antisymm (corner_minimum hk least hx lx hy ly m e uv)
    (corner_minimum hk least hu lu hv lv p f xy)
  have big := same_product xy uv
  rw [←short] at big
  have long := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*y) big
  have add : x+y = u+v :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by nlinarith)
  exact pair_unique add short

private theorem collapse_list {x : ℕ} (g : Good k l) (h : x=a) (t : l.prod=b)
    (hb : Atom k b) : x::l=[a,b] := by
  have y := atom_list g (by rw [t]; exact hb)
  rw [t] at y
  rw [h,y]

private theorem only_two_lists (ha : Atom k a) (hb : Atom k b)
    (hc : Atom k c) (hd : Atom k d) (hp : a*b=n)
    (cover : fiber k (Real.sqrt (n : ℝ)) = {(a,b),(b,a),(c,d),(d,c)})
    (g : Good k l) (prod : l.prod=n) :
    l.Perm [a,b] ∨ l.Perm [c,d] := by
  cases l with
  | nil =>
    rw [List.prod_nil,←hp] at prod
    have := ha.1.1
    have := hb.1.1
    nlinarith
  | cons x l =>
    obtain ⟨px,gl⟩ := parts g
    rw [List.prod_cons] at prod
    have ne : l ≠ [] := by
      intro e
      simp [e] at prod
      exact px.2 a b ha.1 hb.1 (prod.trans hp.symm)
    have pair := mem_pair.mpr ⟨px.1,nonempty_prod gl ne,prod⟩
    rw [cover] at pair
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at pair
    rcases pair with ⟨h,t⟩|⟨h,t⟩|⟨h,t⟩|⟨h,t⟩
    · rw [collapse_list gl h t hb]
      exact Or.inl (.refl _)
    · rw [collapse_list gl h t ha]
      exact Or.inl (List.Perm.swap _ _ _)
    · rw [collapse_list gl h t hd]
      exact Or.inr (.refl _)
    · rw [collapse_list gl h t hc]
      exact Or.inr (List.Perm.swap _ _ _)

/-- The first duplicated coefficient is exactly two, counted up to
permutation. Each class has a two-atom representative. -/
theorem first_over_exact_two (hk : 3 ≤ k) (least : IsLeast {z | Over k z} n) :
    ∃ a b c d : ℕ, Atom k a ∧ Atom k b ∧ Atom k c ∧ Atom k d ∧
      a*b=n ∧ c*d=n ∧ ¬[a,b].Perm [c,d] ∧
      ∀ l : List ℕ, Good k l → l.prod=n → l.Perm [a,b] ∨ l.Perm [c,d] := by
  have h : 1 < k := by omega
  have L := (inverse_residue_minimum h).mp least
  obtain ⟨x,y,hx,lx,hy,ly,m,e⟩ := L.1
  obtain ⟨ha,hb,hc,hd⟩ := trade_atoms h L hx lx hy ly m e
  have hp : x*y*((x+k)*(y+k))=n := by rw [e];ring
  have hq : x*(y+k)*((x+k)*y)=n := by rw [e];ring
  refine ⟨_,_,_,_,ha,hb,hc,hd,hp,hq,?_,fun _ g prod =>
    only_two_lists ha hb hc hd hp (first_over_fiber h L hx lx hy ly m e) g prod⟩
  intro perm
  have eq := perm.sum_eq
  simp only [List.sum_cons,List.sum_nil,add_zero] at eq
  have gap := (trade_size x y k).2
  have : 0 < k^2 := by positivity
  omega


end TriOctagon.SRGEuler
