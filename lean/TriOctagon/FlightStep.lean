module

public import TriOctagon.FlightTurn
public import TriOctagon.FlightEndData

/-! Relate one checked arithmetic step to the complex native map. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Flight
open Alternating
variable {a b c : C} {x y z : ℂ} {s : Box} {k : ℝ}

theorem Contains.norm (h : Contains a x) : In (norm2 a) (‖x‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact (h.1.mul h.1).add (h.2.mul h.2)

theorem Contains.live (h : Contains a x) (ha : 0 < (norm2 a).lo) : x ≠ 0 := by
  have e := (show (0:ℝ) < (norm2 a).lo by exact_mod_cast ha).trans_le h.norm.1
  intro he
  simp [he] at e

theorem Contains.length (h : Contains a x) (ha : 0 < (norm2 a).lo) :
    In (magnitude a) ‖x‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg _)] using! radical h.norm ha.le

theorem Contains.relative (h : Contains a x) (g : Contains b y)
    (ha : 0 < (norm2 a).lo) (hb : 0 < (norm2 b).lo)
    (hd : 0 < (times (magnitude a) (magnitude b)).lo) :
    In (pair a b) (Native.pair x y) := by
  have ht : In (wedge a b) (Real.sin (y.arg-x.arg)) := by
    have hw := ((g.2.mul h.1).sub (g.1.mul h.2)).mul
      (reciprocal ((h.length ha).mul (g.length hb)) hd)
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg (h.live ha),
      Complex.cos_arg (g.live hb)]
    unfold wedge
    convert hw using 1
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [Native.pair,Real.sin_three_mul]
  simpa only [Int.cast_ofNat] using! ((exactInt 3).mul ht).sub ((exactInt 4).mul ht.pow3)

theorem Contains.pre (h : Contains a x) (g : Contains b y) (f : Contains c z)
    (hk : In s k) :
    Contains (stage s a b c)
      (x + (1/20:ℂ)*x*((k:ℂ) - (‖x‖:ℂ)^2) + (1/5:ℂ)*(y+z-2*x)) := by
  have hc := ((exactInt 3).div (show (0:ℤ) < 5 by decide)).add
    ((hk.sub h.norm).div (show (0:ℤ) < 20 by decide))
  have he : (x + (1/20:ℂ)*x*((k:ℂ) - (‖x‖:ℂ)^2) + (1/5:ℂ)*(y+z-2*x)) =
      ((3/5+(k-‖x‖^2)/20:ℝ):ℂ)*x + ((1/5:ℝ):ℂ)*(y+z) := by push_cast; ring
  rw [he]
  simp only [Contains,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  constructor
  · simpa only [Int.cast_ofNat,one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using!
      (hc.mul h.1).add ((g.1.add f.1).div (show (0:ℤ) < 5 by decide))
  · simpa only [Int.cast_ofNat,one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using!
      (hc.mul h.2).add ((g.2.add f.2).div (show (0:ℤ) < 5 by decide))

theorem Contains.output (h : Contains a x) (g : Contains b y) (f : Contains c z)
    (hl : In lambda k) (r : ready a b c) :
    Contains (turn a (kick a b c)) (Native.turn x (k*(Native.pair x y + Native.pair x z))) := by
  obtain ⟨ha,hb,hc,hd,he,hv⟩ := r
  have ht := hl.mul ((h.relative g ha hb hd).add (h.relative f ha hc he))
  have hr := sine_correct ht hv
  have hi := cosine_correct ht hv
  have aux (t : ℝ) : (Complex.exp ((t:ℂ)*Complex.I)).re = Real.cos t ∧
      (Complex.exp ((t:ℂ)*Complex.I)).im = Real.sin t := by
    rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl,rfl⟩
  simp only [Contains,Native.turn,Complex.mul_re,Complex.mul_im,(aux _).1,(aux _).2]
  exact ⟨(h.1.mul hi).sub (h.2.mul hr),(h.1.mul hr).add (h.2.mul hi)⟩

end TriOctagon.Flight
