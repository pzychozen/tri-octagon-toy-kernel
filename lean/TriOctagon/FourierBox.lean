module

public import TriOctagon.Magnetic
public import TriOctagon.GravityBox

/-!
# GM02, normalized Fourier box

Both frozen paths use the same quadratic moments. Integrate the
partial derivative exactly, then bound the resulting cubic in the box.
Only the horizontal components of the unit centre line enter the polynomial.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.FourierBox
open GravityBox (box)

structure Coeff where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  t : ℝ

def mass2 : ℝ := 375001/50000000
def cx := Real.sqrt 3 / 200000000
def cy : ℝ := -3/400000
def vy : ℝ := 3/20000
def mass (z : ℝ) := 3 - 3/10*z + mass2*z^2
def X (z : ℝ) := cx*z^2
def Y (z : ℝ) := vy*z + cy*z^2

def path (z : ℝ) : Readouts.Triad :=
  Magnetic.input + z • (Magnetic.endpoint - Magnetic.input)

theorem native_path (z : ℝ) :
    Readouts.intensity (path z) = mass z ∧ Readouts.wx (path z) = X z ∧
    Readouts.wy (path z) = Y z := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [Readouts.intensity,path,Magnetic.endpoint,Magnetic.gain,Magnetic.input,
    Readouts.wx,Readouts.wy,Readouts.cA,Readouts.cB,Readouts.cC,Readouts.area,hz,ho,
    Complex.normSq_apply,mass,mass2,X,Y,cx,cy,vy]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> rw [hs] <;> ring

def pair (a b i j x y : ℝ) :=
  -a*mass x*mass y + b*(X x*X y + Y x*Y y -
    3*(i*X x+j*Y x)*(i*X y+j*Y y))

/-- The physical factors have been absorbed into the two normalized loads. -/
theorem normalized_pair (a b : ℝ) (n : Stores.V) (x y : ℝ) :
    Stores.energy a b 1 n
      (Magnetic.body (Readouts.intensity (path x)) 1 (path x))
      (Magnetic.body (Readouts.intensity (path y)) 1 (path y)) = pair a b (n 0) (n 1) x y := by
  norm_num [Stores.energy,Stores.dot,Work.gravity,Magnetic.body,Magnetic.axial,pair,
    (native_path x).1,(native_path x).2.1,(native_path x).2.2,
    (native_path y).1,(native_path y).2.1,(native_path y).2.2]

def coeff (a b i j : ℝ) : Coeff :=
  ⟨9/10*a, -3*mass2*a, -9/100*a + b*vy^2*(1-3*j^2),
    3/10*mass2*a + b*vy*(cy*(1-3*j^2)-3*cx*i*j),
    -mass2^2*a + b*(cx^2*(1-3*i^2)+cy^2*(1-3*j^2)-6*cx*cy*i*j)⟩

def poly (c : Coeff) (x y : ℝ) :=
  c.p*(x+y) + c.q*(x^2+y^2) + c.r*x*y + c.s*(x*y^2+x^2*y) + c.t*x^2*y^2

theorem pair_formula (a b i j x y : ℝ) :
    pair a b i j x y = -9*a + poly (coeff a b i j) x y := by
  simp only [pair,coeff,mass,X,Y,poly]
  ring

theorem exchange (a b i j x y : ℝ) : pair a b i j x y = pair a b i j y x := by
  unfold pair
  ring

def slope (c : Coeff) (x y : ℝ) :=
  c.p + 2*c.q*x + c.r*y + c.s*(y^2+2*x*y) + 2*c.t*x*y^2

theorem derivative (a b i j x y : ℝ) :
    HasDerivAt (fun z => pair a b i j z y) (slope (coeff a b i j) x y) x := by
  simp_rw [pair_formula]
  generalize coeff a b i j = c
  let f := hasDerivAt_id' x
  have h := (((((f.add_const y).const_mul c.p).add
    (((f.pow 2).add_const (y^2)).const_mul c.q)).add
    ((f.const_mul c.r).mul_const y)).add
    (((f.mul_const (y^2)).add ((f.pow 2).mul_const y)).const_mul c.s)).add
    ((((f.pow 2).const_mul c.t).mul_const (y^2)))
  convert h.const_add (-9*a) using 1
  · rfl
  unfold slope
  norm_num
  ring

def work (c : Coeff) (x y : ℝ) :=
  c.p + c.q*x + c.r*y/2 + c.s*(y^2+2*x*y)/3 + c.t*x*y^2/2

theorem integrated (c : Coeff) (x y : ℝ) :
    (∫ u in (0:ℝ)..1, slope c (u*x) (u*y)) = work c x y := by
  let F := fun u : ℝ => c.p*u + (c.q*x+c.r*y/2)*u^2 +
    (c.s*(y^2+2*x*y)/3)*u^3 + (c.t*x*y^2/2)*u^4
  have hc : Continuous (fun u => slope c (u*x) (u*y)) := by unfold slope; fun_prop
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt F (slope c (u*x) (u*y)) u := by
    intro u _
    let f := hasDerivAt_id' u
    have h := (((f.const_mul c.p).add ((f.pow 2).const_mul (c.q*x+c.r*y/2))).add
      ((f.pow 3).const_mul (c.s*(y^2+2*x*y)/3))).add ((f.pow 4).const_mul (c.t*x*y^2/2))
    convert h using 1
    unfold slope
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  unfold F work
  ring

structure Bounds (c : Coeff) : Prop where
  p : |c.p| ≤ 225/1000
  q : |c.q| ≤ 6/1000
  r : |c.r| ≤ 68/1000
  s : |c.s| ≤ 3/1000
  t : |c.t| ≤ 2/10000

structure Range (a b i j : ℝ) : Prop where
  gravity : a ∈ Set.Icc (0:ℝ) (1/4)
  magnetic : b ∈ Set.Icc (0:ℝ) 1000000
  ix : |i| ≤ 1
  jy : |j| ≤ 1

theorem straight_load {a b i j t : ℝ} (h : Range a b i j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Range (t*a) (t*b) i j := by
  refine ⟨⟨mul_nonneg ht.1 h.gravity.1,?_⟩,⟨mul_nonneg ht.1 h.magnetic.1,?_⟩,h.ix,h.jy⟩
  · exact (mul_le_of_le_one_left h.gravity.1 ht.2).trans h.gravity.2
  · exact (mul_le_of_le_one_left h.magnetic.1 ht.2).trans h.magnetic.2

theorem unit_direction (n : Stores.V) (hn : Stores.dot n n = 1) :
    |n 0| ≤ 1 ∧ |n 1| ≤ 1 := by
  unfold Stores.dot at hn
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (n 0),sq_nonneg (n 1),sq_nonneg (n 2)]

theorem limits {a b i j : ℝ} (h : Range a b i j) : Bounds (coeff a b i j) := by
  obtain ⟨⟨ha,hA⟩,⟨hb,hB⟩,hi,hj⟩ := h
  have term {x : ℝ} (hx : |x| ≤ 1) : |1-3*x^2| ≤ 2 := by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1,hx.2]
  have hcx : cx ≤ 1/100000000 := by
    unfold cx
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hp : 0 ≤ cx := by unfold cx; positivity
  have hij : |i*j| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg i,abs_nonneg j]
  rw [abs_mul] at hij
  have ht := term hj
  have hu := term hi
  have hd : |cy*(1-3*j^2)-3*cx*i*j| ≤ 16/1000000 := by
    apply (abs_sub _ _).trans
    rw [mul_assoc (3*cx),abs_mul,abs_mul, abs_of_nonneg (show 0 ≤ 3*cx by positivity)]
    norm_num [cy]
    nlinarith [mul_le_mul_of_nonneg_left hij hp]
  have he : |cx^2*(1-3*i^2)+cy^2*(1-3*j^2)-6*cx*cy*i*j| ≤ 12/100000000000 := by
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [mul_assoc (6*cx*cy),abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg cx),
      abs_mul (6*cx),abs_of_nonneg (show 0 ≤ 6*cx by positivity)]
    norm_num [cy]
    nlinarith [mul_le_mul_of_nonneg_left hij hp, mul_le_mul_of_nonneg_left hu (sq_nonneg cx)]
  constructor
  · simp only [coeff,abs_mul,abs_of_nonneg ha]
    norm_num
    linarith
  · simp only [coeff,mass2,abs_mul,abs_of_nonneg ha]
    norm_num
    linarith
  · apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,vy]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left ht hb]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (b*vy),abs_of_nonneg ha,abs_mul b,abs_of_nonneg hb]
    norm_num [mass2,vy]
    nlinarith [mul_le_mul_of_nonneg_left hd hb]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    norm_num [mass2]
    nlinarith [mul_le_mul_of_nonneg_left he hb]

variable {c : Coeff} {x y : ℝ}

private theorem three (p q r : ℝ) : |p+q+r| ≤ |p|+|q|+|r| :=
  (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

private theorem five (p q r s t : ℝ) : |p+q+r+s+t| ≤ |p|+|q|+|r|+|s|+|t| :=
  (three _ _ _).trans (add_le_add_left (add_le_add_left (three _ _ _) _) _)

private theorem terms (hx : x ∈ box) (hy : y ∈ box) :
    0 ≤ x*y ∧ x*y ≤ 9/4 := by
  have a : 0 ≤ x := by linarith [hx.1]
  have b : 0 ≤ y := by linarith [hy.1]
  exact ⟨mul_nonneg a b, by linarith [mul_le_mul hx.2 hy.2 b (by norm_num)]⟩

theorem work_bound (h : Bounds c) (hx : x ∈ box) (hy : y ∈ box) :
    |work c x y| ≤ 37/120 := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨d,e⟩ := hy
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have hm : y^2+2*x*y ≤ 27/4 := by
    nlinarith [(terms ⟨a,b⟩ ⟨d,e⟩).2]
  have hn : x*y^2 ≤ 27/8 := by
    nlinarith [mul_le_mul b (pow_le_pow_left₀ hy' e 2) (sq_nonneg _) (by norm_num)]
  unfold work
  apply (five _ _ _ _ _).trans
  rw [mul_assoc c.t,abs_div,abs_div,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg hx',abs_of_nonneg hy',abs_of_nonneg (show 0 ≤ y^2+2*x*y by positivity),
      abs_of_nonneg (show 0 ≤ x*y^2 by positivity)]
  norm_num
  linarith [h.p, mul_le_mul h.q b hx' (by norm_num), mul_le_mul h.r e hy' (by norm_num),
    mul_le_mul h.s hm (by positivity) (by norm_num),mul_le_mul h.t hn (by positivity) (by norm_num)]

def residual (c : Coeff) (x y : ℝ) := x-1 + work c x y/2

private theorem estimate (h : Bounds c) (u v w : ℝ) (hu : |u| ≤ 1/2)
    (hv : |v| ≤ 3) (hw : |w| ≤ 27/8) :
    |c.q + c.r*u + c.s*v + c.t*w| ≤ 73/1440 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (three _ _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul]
  linarith [h.q,mul_le_mul h.r hu (abs_nonneg _) (by norm_num),
    mul_le_mul h.s hv (abs_nonneg _) (by norm_num),mul_le_mul h.t hw (abs_nonneg _) (by norm_num)]

theorem strict (h : Bounds c) : StrictMonoOn (fun x => residual c x x) box := by
  intro x hx y hy hxy
  have hs := estimate h (1/2) (x+y) ((x^2+x*y+y^2)/2) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    (by rw [abs_le]; constructor <;> nlinarith [(terms hx hy).1,(terms hx hy).2,
      (terms hx hx).2,(terms hy hy).2])
  have hpos := (abs_le.mp hs).1
  have g := mul_lt_mul_of_pos_left (show 0 < 1+(c.q+c.r*(1/2)+c.s*(x+y)+
    c.t*((x^2+x*y+y^2)/2))/2 by linarith) (sub_pos.mpr hxy)
  unfold residual work
  linarith

theorem symmetric (h : Bounds c) (hx : x ∈ box) (hy : y ∈ box)
    (ha : residual c x y = 0) (hb : residual c y x = 0) : x = y := by
  have hs := estimate h (-1/2) (-(x+y)/3) (-x*y/2) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    (by rw [abs_le]; constructor <;> linarith [(terms hx hy).1,(terms hx hy).2])
  have hp : 0 < 1+(c.q+c.r*(-1/2)+c.s*(-(x+y)/3)+c.t*(-x*y/2))/2 := by
    linarith [(abs_le.mp hs).1]
  have hz : (x-y)*(1+(c.q+c.r*(-1/2)+c.s*(-(x+y)/3)+c.t*(-x*y/2))/2) = 0 := by
    unfold residual work at ha hb
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

def Solves (c : Coeff) (p : ℝ × ℝ) := p.1 ∈ box ∧ p.2 ∈ box ∧
  residual c p.1 p.2 = 0 ∧ residual c p.2 p.1 = 0

theorem unique_pair {a b i j : ℝ} (hr : Range a b i j) :
    ∃! p, Solves (coeff a b i j) p := by
  let k := coeff a b i j
  have h : Bounds k := limits hr
  have f : Continuous (fun z => residual k z z) := by unfold residual work; fun_prop
  have hl : (1/2:ℝ) ∈ box := by norm_num [box]
  have hu : (3/2:ℝ) ∈ box := by norm_num [box]
  have lo : residual k (1/2) (1/2) ≤ 0 := by
    unfold residual
    linarith [(abs_le.mp (work_bound h hl hl)).2]
  have hi : 0 ≤ residual k (3/2) (3/2) := by
    unfold residual
    linarith [(abs_le.mp (work_bound h hu hu)).1]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/2 ≤ 3/2) f.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  refine ⟨(x,x),⟨hx,hx,he,he⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu',hv',ea,eb⟩
  dsimp only at hu' hv' ea eb
  obtain rfl := symmetric h hu' hv' ea eb
  rw [(strict h).injOn hu' hx (ea.trans he.symm)]

theorem positive_range (h : Bounds c) (hx : x ∈ box) (hy : y ∈ box)
    (hs : residual c x y = 0) :
    203/240 ≤ x ∧ x ≤ 277/240 ∧ 83/120 ≤ 2*x-1 ∧ 2*x-1 ≤ 157/120 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (work_bound h hx hy)
  unfold residual at hs
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end TriOctagon.FourierBox
