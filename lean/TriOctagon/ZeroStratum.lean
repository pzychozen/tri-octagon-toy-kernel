module

public import TriOctagon.Coherence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! NRG, observables and closure. Regular phase extraction from H alone,
and the two distinct Gram values in the zero-prestage experiment. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Coherence
open Native Symmetry
open scoped ComplexConjugate Real

def cis (d : ℝ) := Complex.exp ((d:ℂ) * Complex.I)
theorem cis_unit (d : ℝ) : ‖cis d‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_sub (a b : ℝ) : cis a * conj (cis b) = cis (a-b) := by
  simp only [cis, ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem pair_phase (z w : ℂ) :
    pair z w = ((cis w.arg * conj (cis z.arg))^3).im := by
  rw [cis_sub, cis, ← Complex.exp_natCast_mul, pair, ← Complex.exp_ofReal_mul_I_im]
  congr 2
  push_cast
  ring

theorem pair_gram {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    pair z w = ((w * conj z / ((‖w‖:ℂ)*(‖z‖:ℂ)))^3).im := by
  have e : (‖w‖:ℂ) * cis w.arg = w := Complex.norm_mul_exp_arg_mul_I _
  have f : (‖z‖:ℂ) * cis z.arg = z := Complex.norm_mul_exp_arg_mul_I _
  rw [pair_phase]
  suffices cis w.arg * conj (cis z.arg) = w * conj z / ((‖w‖:ℂ)*(‖z‖:ℂ)) by rw [this]
  apply (eq_div_iff (by simp [hw,hz])).mpr
  calc
    _ = ((‖w‖:ℂ)*cis w.arg) * conj ((‖z‖:ℂ)*cis z.arg) := by
      rw [map_mul,Complex.conj_ofReal]; ring
    _ = _ := by rw [e,f]

variable {n : ℕ}
abbrev Gram (n : ℕ) := ZMod n → ZMod n → ℂ

def gramPair (H : Gram n) (i j : ZMod n) :=
  ((H j i / ((Real.sqrt (H j j).re:ℂ) * (Real.sqrt (H i i).re:ℂ)))^3).im
def gramKick (l : ℝ) (H : Gram n) (i : ZMod n) :=
  l * (gramPair H i (i-1) + gramPair H i (i+1))
def gramSync (l : ℝ) (H : Gram n) : Gram n :=
  fun i j => H i j * cis (gramKick l H i - gramKick l H j)

theorem entry_kick (v : State n) (l : ℝ) (i j : ZMod n) :
    raw (sync l v) i j = raw v i j * cis (kick l v i - kick l v j) := by
  rw [← cis_sub]
  simp only [raw, sync, turn, map_mul, cis]
  ring

theorem gram_regular (v : State n) (h : ∀ i, v i ≠ 0) (l : ℝ) :
    raw (sync l v) = gramSync l (raw v) := by
  have hp (i j : ZMod n) : gramPair (raw v) i j = pair (v i) (v j) := by
    rw [gramPair, diagonal, diagonal, Complex.ofReal_re, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),pair_gram (h i) (h j)]
    rfl
  funext i j
  simp only [entry_kick,gramSync,gramKick,hp,kick]

def base : State 3 := ![1,-1,0] ∘ (fun i => (⟨i.val,i.val_lt⟩ : Fin 3))
def phase := cis (π/6)
def shifted := rotate phase base

theorem identical_input : raw shifted = raw base := raw_rotate _ (cis_unit _)

theorem phase_arg : phase.arg = π/6 := by
  rw [phase,cis,Complex.arg_exp_mul_I,(toIocMod_eq_self Real.two_pi_pos).mpr]
  constructor <;> linarith [Real.pi_pos]

theorem kicks_at_zero (l : ℝ) :
    kick l base 0 = 0 ∧ kick l base 1 = 0 ∧
    kick l shifted 0 = -l ∧ kick l shifted 1 = l := by
  have a : pair 1 (-1) = 0 := by simp [pair, Real.sin_three_mul]
  have b : pair 1 0 = 0 := by simp [pair]
  have d : pair (-1) 0 = 0 := by simp [pair, Real.sin_three_mul]
  have hp : phase ≠ 0 := Complex.exp_ne_zero _
  have p : pair phase (-phase) = 0 := by
    simpa using (pair_rotate hp one_ne_zero (neg_ne_zero.mpr one_ne_zero)).trans a
  have u : pair phase 0 = -1 := by
    rw [pair, phase_arg,Complex.arg_zero,show 3*(0-π/6) = -(π/2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
  have him : 0 < phase.im := by
    rw [phase,cis,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_six]
    norm_num
  have w : pair (-phase) 0 = 1 := by
    rw [pair,Complex.arg_neg_eq_arg_sub_pi_of_im_pos him,phase_arg,Complex.arg_zero,
      show 3*(0-(π/6-π)) = π/2 + 2*π by ring,Real.sin_add_two_pi,Real.sin_pi_div_two]
  have h0 : (0:ZMod 3)-1 = 2 := by decide
  have h1 : (1:ZMod 3)+1 = 2 := by decide
  have h2 : base 2 = 0 := rfl
  have h3 : base 1 = -1 := rfl
  have h4 : base 0 = 1 := rfl
  simp only [kick,shifted,rotate,h0,h1,h2,h3,h4,zero_add,sub_self,mul_neg,mul_one,mul_zero]
  rw [pair_swap 1 (-1),pair_swap phase (-phase)]
  simp [a,b,d,p,u,w]

theorem zero_entries (k : Wells 3) :
    raw (step 0 0 (1/10) k base) 0 1 = -1 ∧
    raw (step 0 0 (1/10) k shifted) 0 1 = -cis (-1/5) := by
  obtain ⟨a,b,c,d⟩ := kicks_at_zero (1/10)
  have hp (x : State 3) : pre 0 0 k x = x := by funext j; simp [pre]
  have hb : raw base 0 1 = -1 := by
    change (1:ℂ) * conj (-1) = -1
    simp
  simp only [step,hp,entry_kick,identical_input,a,b,c,d,hb]
  norm_num [cis]

theorem zero_exception (k : Wells 3) :
    raw shifted = raw base ∧
    (raw (step 0 0 (1/10) k shifted) 0 1).re ≠
    (raw (step 0 0 (1/10) k base) 0 1).re := by
  refine ⟨identical_input,?_⟩
  rw [(zero_entries k).1,(zero_entries k).2,Complex.neg_re,Complex.neg_re,
    Complex.one_re,cis,Complex.exp_ofReal_mul_I_re,neg_div,Real.cos_neg]
  have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)
    (show (1/5:ℝ) ∈ Set.Icc 0 π from ⟨by norm_num,by linarith [Real.two_le_pi]⟩)
    (by norm_num)
  rw [Real.cos_zero] at h
  linarith

end TriOctagon.Coherence
