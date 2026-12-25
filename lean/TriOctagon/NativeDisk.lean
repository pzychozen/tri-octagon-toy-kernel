module

public import TriOctagon.Translation

/-!
# GM06 C16. From the three translated disks to the central leading term

Use the fixed source order (2,0,1) and the actual weights of the empty
Fourier launch. Receiver projections use +y and separation is along +z.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NativeDisk

open Green Stores Translation DiskSource DiskBundle Real Set Loops MomentLaw NewtonKernel
open ReceiverBound

def z : V := ![0,0,1]
def y : V := ![0,1,0]
def vec (p : Shell.Point) : V := ![p.1,p.2.1,p.2.2]
def order : Fin 3 → ZMod 3 := ![2,0,1]
def h (i : Fin 3) := -vec (axisY (order i))
def n (i : Fin 3) := vec (nu (order i))
def j (α : ℝ) := vec (launch α)

theorem units : dot z z = 1 ∧ dot y y = 1 := by norm_num [z,y,dot]

theorem axes (i : Fin 3) : dot (h i) (h i) = 1 ∧ dot (n i) (n i) = 1 := by
  fin_cases i <;> norm_num [h,n,vec,nu,Shell.cross,Shell.ez,dot,axisY,order,
    show (2 : ZMod 3) ≠ 1 by decide,show (2 : ZMod 3) ≠ 0 by decide]
  all_goals constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem weight_sum (α : ℝ) : (∑ i, |j α i|) = weight α := by
  simp [Fin.sum_univ_three,j,vec,weight]

theorem aggregate (α : ℝ) : (∑ i, j α i * dot (n i) y) = α * Wy := by
  norm_num [Fin.sum_univ_three,j,n,y,vec,nu,Shell.cross,Shell.ez,dot,axisY,order,
    show (2 : ZMod 3) ≠ 1 by decide,show (2 : ZMod 3) ≠ 0 by decide,launch,Wy]
  linear_combination 19*α/400000 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem axial (R : ℝ) (hR : 0 < R) (i : Fin 3) :
    hess (R • z) (n i) y = -(dot (n i) y) / R^3 := by
  have he : magnitude (R • z) = R := by
    rw [magnitude,show dot (R • z) (R • z) = R^2 by
      simp [z,dot]; ring,Real.sqrt_sq hR.le]
  rw [hess,invR,invR,he,show dot (R • z) y = 0 by simp [z,y,dot]]
  ring

def central (R a g α : ℝ) (i : Fin 3) :=
  g*j α i/(4*π) * (π*a^2*hess (R • z) (n i) y)

theorem central_sum {R : ℝ} (hR : 0 < R) (a g α : ℝ) :
    (∑ i, central R a g α i) = leading g α a R := by
  have he (i : Fin 3) :
      central R a g α i = -(g*a^2)/(4*R^3) * (j α i * dot (n i) y) := by
    rw [central,axial R hR]
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum,aggregate,leading]
  ring

def part (ℓ a R : ℝ) := 6*a^2*ℓ/(R-ℓ)^4 + 3*a^4/(2*(R-ℓ-a)^5)
def centerAt (R ℓ : ℝ) (i : Fin 3) := offset R ℓ z (h i)

theorem distance {R ℓ r : ℝ} (i : Fin 3) (A : Frame) (θ : ℝ)
    (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    R-ℓ-r ≤ dot z (centerAt R ℓ i + r • A.dir θ) :=
  (sub_le_sub (shift units.1 (axes i).1 hℓ R) (le_refl r)).trans
    (extend units.1 (A.speed θ) hr)

theorem one {R ℓ a g : ℝ} (α : ℝ) (i : Fin 3) (A : Frame)
    (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hg : 0 < g) (hR : 0 < R-ℓ-a)
    (hi : Good a (values (centerAt R ℓ i) (n i) y A)) :
    |g*j α i/(4*π) * disk a (values (centerAt R ℓ i) (n i) y A) - central R a g α i| ≤
      g*|j α i| * part ℓ a R := by
  have hd := translated hℓ (by linarith : ℓ < R) units.1 (axes i).1 (axes i).2 units.2
  have hb := Translation.centered A ha hR (axes i).2 units.2 (X := centerAt R ℓ i)
    (fun r hr θ => (sub_le_sub_left hr.2 _).trans
      ((distance i A θ hℓ hr.1).trans (vertical units.1))) hi
  let Q := π*a^2*hess (centerAt R ℓ i) (n i) y
  rw [central,← mul_sub,abs_mul,abs_div,abs_mul,abs_of_pos hg,abs_of_pos (by positivity : 0 < 4*π)]
  have ht := abs_sub_le (disk a (values (centerAt R ℓ i) (n i) y A)) Q
    (π*a^2*hess (R • z) (n i) y)
  unfold Q at ht
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < π*a^2)] at ht
  have he := ht.trans (add_le_add hb (mul_le_mul_of_nonneg_left hd (by positivity)))
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by
    have hp : 0 < R-ℓ := by linarith
    unfold part
    field_simp
    ring)

end TriOctagon.NativeDisk
