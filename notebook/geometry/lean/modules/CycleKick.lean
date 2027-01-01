import CycleChord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Pointwise separation under every partial simultaneous kick. -/
noncomputable section
namespace TriOctagon.CycleKick
open StripGraph Alternating
open Strip (V)
open StripNewton (Parameters domain)
open Readouts (Triad mirror)
open CycleBoxes CycleSign
open Native (turn sync kick)

theorem turn_bound (a b : ℂ) (r s : ℝ) :
    ‖turn a r - turn b s‖ ≤ ‖a-b‖ + ‖b‖ * |r-s| := by
  let e (v : ℝ) := Complex.exp ((v:ℂ)*Complex.I)
  have he : ‖e (s-r)-1‖ ≤ |r-s| := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    unfold e
    rw [mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hf : e s = e (s-r)*e r := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have eq : turn a r - turn b s = (a-b-b*(e (s-r)-1))*e r := by
    change a*e r-b*e s = _
    rw [hf]
    ring
  rw [eq,norm_mul,show ‖e r‖ = 1 by simp [e],mul_one]
  refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem turn_norm (z : ℂ) (s : ℝ) : ‖turn z s‖ = ‖z‖ := by simp [turn]

def Tiny (a : Boxes.Box) : Prop :=
  -Boxes.S ≤ 25*a.lo ∧ 25*a.hi ≤ Boxes.S

theorem tiny {a : Boxes.Box} {x : ℝ} (h : Boxes.In a x) (ha : Tiny a) : |x| ≤ 1/25 := by
  have l : -(Boxes.S:ℝ) ≤ 25*a.lo := by exact_mod_cast ha.1
  have u : 25*(a.hi:ℝ) ≤ Boxes.S := by exact_mod_cast ha.2
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ Boxes.positive).mp <;> linarith only [l,u,h.1,h.2]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Model} {z : V}

theorem prestage (hp : Parameters p) (hz : z ∈ domain) :
    Clear (stage p z) ∧ ‖stage p z 0-stage p z 1‖ ≤ 1/10 := by
  have h := hp.fullInput hz
  have r (i : Site) := (h.real_pre i
    ((by decide +kernel : ∀ j : Site, (pr full j).ok = true) i)).1
  have s (i : Site) := (h.imag_pre i
    ((by decide +kernel : ∀ j : Site, (pi full j).ok = true) i)).1
  have a := tiny ((r 0).sub (r 1)) (by unfold Tiny; decide +kernel)
  have b := tiny ((s 0).sub (s 1)) (by unfold Tiny; decide +kernel)
  refine ⟨⟨a.trans (by norm_num),b.trans (by norm_num),large ((r 2).sub (r 0))
    (by decide +kernel)⟩,?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith only [abs_le.mp a,abs_le.mp b]

theorem narrow_turn (hp : Parameters p) (hz : z ∈ domain)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : Narrow (sync (s*p.l) (stage p z)) := by
  have h := hp.fullInput hz
  have k (i : Site) := (h.kick i
    ((by decide +kernel : ∀ j : Site, (StripGraph.delta full j).ok = true) i)).1
  have r (i : Site) := (h.radius i (h.valid i).1).1
  have c := tiny ((k 0).sub (k 1)) (by unfold Tiny; decide +kernel)
  have e : ‖stage p z 1‖ ≤ 2 := by
    apply (mul_le_mul_iff_left₀ Boxes.positive).mp
    exact le_trans (r 1).2 (by exact_mod_cast
      (by decide +kernel : (rad full 1).v.hi ≤ 2 * Boxes.S))
  have f := large ((r 2).sub (r 0)) (by decide +kernel)
  have gap : |kick (s*p.l) (stage p z) 0-kick (s*p.l) (stage p z) 1| ≤ 1/25 := by
    have eq (i : Site) : kick (s*p.l) (stage p z) i = s*kick p.l (stage p z) i := by
      unfold kick; ring
    rw [eq,eq,← mul_sub,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans c
  have a : ‖sync (s*p.l) (stage p z) 0-sync (s*p.l) (stage p z) 1‖ ≤ 1/10+2*(1/25) :=
    (turn_bound _ _ _ _).trans (add_le_add (prestage hp hz).2
      (mul_le_mul e gap (abs_nonneg _) (by norm_num)))
  have b : 2/5 ≤ ‖edge (sync (s*p.l) (stage p z))‖ := by
    unfold edge
    rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    simp only [sync,turn_norm]
    exact f
  unfold Narrow
  linarith only [a,b]

end TriOctagon.CycleKick
