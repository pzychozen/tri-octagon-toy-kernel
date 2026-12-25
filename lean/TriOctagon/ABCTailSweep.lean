module
public import TriOctagon.ABCScan
public import TriOctagon.ABCTailBounds

/-! Simultaneous Horner enclosure for the removable trigonometric terms,
including the derivative for each of the five state coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open Boxes StripJet

theorem coeff_sound (s : Bool) (i : ℕ) : In (coeff s i) (tailCoeff s i) := by
  have h := (exactInt ((-1)^(i+1))).div (show (0:ℤ) < Nat.factorial (2*i+if s then 3 else 2)
    by exact_mod_cast Nat.factorial_pos _)
  push_cast at h
  exact h

theorem series_sound (s : Bool) {a : Box} {w : ℝ} (hw : In a w) (i n : ℕ) :
    In (series s a i n).1 (horner s w i n).1 ∧
    In (series s a i n).2 (horner s w i n).2 := by
  induction n generalizing i with
  | zero => simp [series,horner,In,int]
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (i+1)
    exact ⟨(p.mul hw).add (coeff_sound s i),(q.mul hw).add p⟩

theorem pad_sound {a : Box} {w y : ℝ} (hw : In a w) (hy : |y-w| ≤ 1/10^29) :
    In (pad a) y := by
  have he : In ⟨-10,10⟩ (y-w) := by
    rw [abs_le] at hy
    norm_num [In,S]
    constructor <;> linarith
  simpa only [pad,add_sub_cancel] using hw.add he

theorem enc_trig (s : Bool) {z : V} {a : Jet} {f : V → ℝ} (hf : Enc z a f) :
    Enc z (trig s a) (fun x => tail s (f x)) := by
  intro h
  simp only [trig,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨v,df,q⟩ := hf h.1
  have hw : |f z| ≤ 1 := by
    have hl : -(S:ℝ) ≤ a.v.lo := by exact_mod_cast h.2.1
    have hu : (a.v.hi:ℝ) ≤ S := by exact_mod_cast h.2.2
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_left₀ Boxes.positive).mp <;> linarith [v.1,v.2]
  obtain ⟨d,hd,hv,hs⟩ := tail_bounds s hw
  obtain ⟨p,p'⟩ := series_sound s v 0 14
  have ht := hd.comp_hasFDerivAt z df.hasFDerivAt
  refine ⟨pad_sound p hv,ht.differentiableAt,fun j => ?_⟩
  rw [show fderiv ℝ (fun x => tail s (f x)) z = _ from ht.fderiv]
  exact (pad_sound p' hs).mul (q j)

end TriOctagon.ABC.Sweep
