module

public import TriOctagon.TubeSurface

/-! The five exact Cartesian CA04 launches and their first chart coordinates.
The common numerator scale below is 2^55. The order is A0p_RETURN,
Bhalf_RETURN, Bthreehalf_RETURN, Czero_RETURN, Cquarter_RETURN. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes
open ZInterval (root invert reciprocal radical)
open ReturnBox (Plane)
open Fading (Point On length torque delta advance kick)

def startA : Box := ⟨380530127 * 10^21,380587787 * 10^21⟩
def startB : Box := ⟨56676983 * 10^21,59687983 * 10^21⟩
def denom : ℤ := 36028797018963968
def numX : Fin 5 → ℤ := ![42351576431181304,42354939120252992,42348171228200040,42356441709631536,42326820435322144]
def numY : Fin 5 → ℤ := ![4798288150130441,4768514181329064,4828249062022799,4755148901607617,5011972387580551]
def numZ : Fin 5 → ℤ := ![16764286786726244,16764286786726244,16764286786726242,16764286786726244,16764286786726242]
noncomputable def input (i : Fin 5) : Point :=
  (⟨(numX i:ℝ)/denom,(numY i:ℝ)/denom⟩,(numZ i:ℝ)/denom)
noncomputable def trial (i : Fin 5) := input i + delta (1/32) (input i) 0

def rawX (i : Fin 5) := over (int (numX i)) denom
def rawY (i : Fin 5) := over (int (numY i)) denom
def rawZ (i : Fin 5) := over (int (numZ i)) denom
def atZero := over (int 9) 640
def tx (i : Fin 5) := plus (rawX i) (times atZero
  (minus (sq (rawY i)) (times (rawX i) (rawZ i))))
def ty (i : Fin 5) := plus (rawY i) (times atZero
  (minus (sq (rawZ i)) (times (rawX i) (rawY i))))
def tz (i : Fin 5) := plus (rawZ i) (times atZero
  (minus (sq (rawX i)) (times (rawY i) (rawZ i))))
def planar (i : Fin 5) := plus (sq (tx i)) (sq (ty i))
def spatial (i : Fin 5) := plus (sq (tz i)) (planar i)
def south (i : Fin 5) := plus (root (planar i)) (tx i)
def startC (i : Fin 5) := times (tz i) (invert (root (spatial i)))
def startV (i : Fin 5) := times (ty i) (invert (south i))

theorem start_check : ∀ i,
    0 ≤ (planar i).lo ∧ 0 ≤ (spatial i).lo ∧
    0 < (root (spatial i)).lo ∧ 0 < (south i).lo ∧
    startA.lo ≤ (startC i).lo ∧ (startC i).hi ≤ startA.hi ∧
    startB.lo ≤ (startV i).lo ∧ (startV i).hi ≤ startB.hi := by
  decide +kernel

theorem input_bounds (i : Fin 5) :
    1 ≤ (input i).1.re ∧ (input i).1.re ≤ 6/5 ∧
    0 ≤ (input i).1.im ∧ (input i).1.im ≤ 1/2 ∧
    0 ≤ (input i).2 ∧ (input i).2 ≤ 1/2 := by
  fin_cases i <;> norm_num [input,numX,numY,numZ,denom]

theorem on_input (i : Fin 5) : On (input i) := by
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := input_bounds i
  constructor
  · exact le_trans (by linarith only [hx]) (Complex.re_le_norm _)
  · have he := Fading.length_sq (input i)
    rw [Fading.sq] at he
    have ha := pow_le_pow_left₀ (show 0 ≤ (input i).1.re by linarith) hx' 2
    have hb := pow_le_pow_left₀ hy hy' 2
    have hc := pow_le_pow_left₀ hz hz' 2
    nlinarith only [he,ha,hb,hc]

theorem trial_eq (i : Fin 5) : trial i = input i + (9/640:ℝ) • torque (input i) := by
  have hh := (ReturnSurface.unclipped (on_input i) 0).2.1
  rw [trial,delta,hh,kick,smul_smul]
  norm_num [Fading.H]

theorem trial_data (i : Fin 5) :
    In (tx i) (trial i).1.re ∧ In (ty i) (trial i).1.im ∧ In (tz i) (trial i).2 := by
  have hx : In (rawX i) (input i).1.re := (exactInt _).div (by decide +kernel : 0 < denom)
  have hy : In (rawY i) (input i).1.im := (exactInt _).div (by decide +kernel : 0 < denom)
  have hz : In (rawZ i) (input i).2 := (exactInt _).div (by decide +kernel : 0 < denom)
  have hk : In atZero (9/640) := by
    simpa only [atZero,Int.cast_ofNat] using (exactInt 9).div (show (0:ℤ)<640 by decide)
  rw [trial_eq]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,torque]
  exact ⟨hx.add (hk.mul (hy.pow2.sub (hx.mul hz))),hy.add (hk.mul (hz.pow2.sub (hx.mul hy))),
    hz.add (hk.mul (hx.pow2.sub (hy.mul hz)))⟩

private theorem broaden {a b : Box} {x : ℝ} (hx : In a x) (hl : b.lo ≤ a.lo) (hu : a.hi ≤ b.hi) :
    In b x :=
  ⟨(show (b.lo:ℝ) ≤ a.lo by exact_mod_cast hl).trans hx.1,
    hx.2.trans (by exact_mod_cast hu)⟩

theorem initial (i : Fin 5) :
    ∃ x : Plane, In startA x.1 ∧ In startB x.2 ∧ advance (1/32) 0 (input i) = lift x := by
  obtain ⟨hp,hs,hr,hd,hc,hc',hv,hv'⟩ := start_check i
  obtain ⟨hx,hy,hz⟩ := trial_data i
  have h₁ : In (planar i) (‖(trial i).1‖^2) := by
    rw [Fading.sq]
    exact hx.pow2.add hy.pow2
  have h₂ : In (spatial i) (length (trial i)^2) := by
    rw [Fading.length_sq]
    exact hz.pow2.add h₁
  have hl := radical h₂ hs
  rw [Real.sqrt_sq (show 0 ≤ length (trial i) from norm_nonneg _)] at hl
  have hh := radical h₁ hp
  rw [Real.sqrt_sq (norm_nonneg _)] at hh
  have hq := hh.add hx
  refine ⟨read (trial i),?_,?_,remap_lift (StripJet.positive_of hq hd)⟩
  · simpa only [read,div_eq_mul_inv] using broaden (hz.mul (reciprocal hl hr)) hc hc'
  · simpa only [read,div_eq_mul_inv] using broaden (hy.mul (reciprocal hq hd)) hv hv'

end TriOctagon.Tube
