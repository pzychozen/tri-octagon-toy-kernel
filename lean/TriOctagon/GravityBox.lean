module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # GM02 gravity gain box and the two rejected roots -/

@[expose] public section
noncomputable section
namespace TriOctagon.GravityBox

def cubic (γ ζ x : ℝ) := x-1-γ*x*(1+ζ*x^2)
def Solves (γ ζ x y : ℝ) :=
  x = 1+γ*x*(1+ζ*y^2) ∧ y = 1+γ*y*(1+ζ*x^2)
def box := Set.Icc (1/2 : ℝ) (3/2)

structure Range (γ ζ : ℝ) : Prop where
  low : 0 ≤ γ
  high : γ ≤ 1/10
  positive : 0 < ζ
  bound : ζ ≤ 1/300000000

variable {γ ζ : ℝ}

theorem diagonal (γ ζ x : ℝ) : Solves γ ζ x x ↔ cubic γ ζ x = 0 := by
  unfold Solves cubic
  constructor <;> intro h
  · linarith [h.1]
  · constructor <;> linarith

theorem equal_gains (h : Range γ ζ) {x y : ℝ} (hx : x ∈ box) (hy : y ∈ box)
    (hs : Solves γ ζ x y) : x = y := by
  have hp : 0 < 1-γ+γ*ζ*x*y := by
    have hxy : 0 < x*y := mul_pos (by linarith [hx.1]) (by linarith [hy.1])
    linarith [h.high,mul_nonneg (mul_nonneg h.low h.positive.le) hxy.le]
  have hz : (x-y)*(1-γ+γ*ζ*x*y) = 0 := by linarith [hs.1,hs.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

private theorem small (h : Range γ ζ) : γ*ζ < 1/1000 := by
  have := mul_le_mul h.high h.bound h.positive.le (by norm_num)
  linarith

theorem increasing (h : Range γ ζ) : StrictMonoOn (cubic γ ζ) box := by
  intro x hx y hy he
  have hx' : x^2 ≤ (3/2:ℝ)^2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 _
  have hy' : y^2 ≤ (3/2:ℝ)^2 := pow_le_pow_left₀ (by linarith [hy.1]) hy.2 _
  have hu : x^2 + x*y + y^2 ≤ 27/4 := by nlinarith [sq_nonneg (x-y)]
  have hw : 0 < 1-γ-γ*ζ*(x^2+x*y+y^2) := by
    linarith [h.high,small h,mul_le_mul_of_nonneg_left hu (mul_nonneg h.low h.positive.le)]
  rw [← sub_pos]
  calc
    _ = (y-x)*(1-γ-γ*ζ*(x^2+x*y+y^2)) := by unfold cubic; ring
    _ > 0 := mul_pos (by linarith) hw

private theorem intermediate {a b : ℝ} (hab : a ≤ b)
    (ha : cubic γ ζ a ≤ 0) (hb : 0 ≤ cubic γ ζ b) :
    ∃ x ∈ Set.Icc a b, cubic γ ζ x = 0 := by
  have hc : Continuous (cubic γ ζ) := by unfold cubic; fun_prop
  exact intermediate_value_Icc hab hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ha,hb⟩)

theorem selected (h : Range γ ζ) :
    ∃! x, x ∈ box ∧ cubic γ ζ x = 0 := by
  have ha : cubic γ ζ 1 ≤ 0 := by unfold cubic; nlinarith [h.low,h.positive]
  have hb : 0 ≤ cubic γ ζ (3/2) := by unfold cubic; linarith [h.high,small h]
  obtain ⟨x,⟨hx,hy⟩,he⟩ := intermediate (by norm_num) ha hb
  have hbox : x ∈ box := ⟨by linarith,hy⟩
  refine ⟨x,⟨hbox,he⟩,?_⟩
  rintro y ⟨hy',he'⟩
  exact (increasing h).injOn hy' hbox (he'.trans he.symm)

theorem unique_pair (h : Range γ ζ) :
    ∃! p : ℝ × ℝ, p.1 ∈ box ∧ p.2 ∈ box ∧ Solves γ ζ p.1 p.2 := by
  obtain ⟨x,⟨hx,he⟩,hu⟩ := selected h
  refine ⟨(x,x),⟨hx,hx,(diagonal ..).mpr he⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hs⟩
  dsimp only at ha hb hs
  obtain rfl := equal_gains h ha hb hs
  rw [hu a ⟨ha,(diagonal ..).mp hs⟩]

private theorem root_sum (h : Range γ ζ) (hg : 0 < γ) {x y z : ℝ}
    (hx : cubic γ ζ x = 0) (hy : cubic γ ζ y = 0) (hz : cubic γ ζ z = 0)
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : x+y+z = 0 := by
  have d {u : ℝ} (hu : cubic γ ζ u = 0) (hne : x ≠ u) :
      1-γ-γ*ζ*(x^2+x*u+u^2) = 0 := by
    have he : (x-u)*(1-γ-γ*ζ*(x^2+x*u+u^2)) = 0 := by
      unfold cubic at hx hu
      linarith
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have e : γ*ζ*(y-z)*(x+y+z) = 0 := by linarith [d hy a,d hz b]
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_pos hg h.positive).ne' (sub_ne_zero.mpr c))

theorem three_roots (h : Range γ ζ) (hg : 0 < γ) :
    ∃ a b c, a < 0 ∧ b ∈ box ∧ 2 < c ∧
      ∀ x, cubic γ ζ x = 0 ↔ x = a ∨ x = b ∨ x = c := by
  let M := 2+2/(γ*ζ)
  have hp := mul_pos hg h.positive
  have hM : 2 < M := by unfold M; linarith [div_pos (by norm_num : (0:ℝ) < 2) hp]
  have hm : 2 ≤ γ*ζ*M := by
    unfold M
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith
  have big := mul_le_mul_of_nonneg_right hm (sq_nonneg M)
  have pos : 0 < cubic γ ζ (-M) := by unfold cubic; nlinarith
  have neg : cubic γ ζ M < 0 := by unfold cubic; nlinarith
  have mid : 0 < cubic γ ζ 2 := by unfold cubic; linarith [small h,h.high]
  have hc : Continuous (cubic γ ζ) := by unfold cubic; fun_prop
  have hz : cubic γ ζ 0 < 0 := by norm_num [cubic]
  obtain ⟨a,⟨_,ha⟩,ea⟩ := intermediate_value_Icc' (by linarith : -M ≤ 0) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hz.le,pos.le⟩)
  obtain ⟨b,⟨hb,eb⟩,_⟩ := selected h
  obtain ⟨c,⟨hh,_⟩,ec⟩ := intermediate_value_Icc' (by linarith : 2 ≤ M) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨neg.le,mid.le⟩)
  refine ⟨a,b,c,lt_of_le_of_ne ha ?_,hb,lt_of_le_of_ne hh ?_,?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · intro x
    constructor
    · intro ex
      by_cases xa : x = a
      · exact Or.inl xa
      by_cases xb : x = b
      · exact Or.inr (Or.inl xb)
      have ab : a ≠ b := by linarith [hb.1]
      have ac : a ≠ c := by linarith
      have bc : b ≠ c := by linarith [hb.2]
      exact Or.inr (Or.inr (by
        linarith [root_sum h hg ea eb ec ab ac bc,root_sum h hg ea eb ex ab (Ne.symm xa) (Ne.symm xb)]))
    · rintro (rfl | rfl | rfl) <;> assumption

end TriOctagon.GravityBox
