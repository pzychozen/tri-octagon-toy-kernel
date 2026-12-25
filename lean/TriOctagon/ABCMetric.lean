module

public import TriOctagon.ABCStateSweep
public import TriOctagon.ABCDynamicFrame

/-! Strict contraction on every ABC patch. In the last row only, replace
the explicit factor μ by 1/100. The actual row is a convex combination
with the identity, strictly below one for arbitrarily small positive μ. -/
@[expose] public section
namespace TriOctagon.ABC.MetricTest
open Boxes Sweep ZInterval BranchPatches FlipArithmetic
open Strip (V M)

def widths (i : I) : ℤ := ![15,15,12,16,10] i
def delta (i j : I) : ℤ := if i = j then 1 else 0
def entry (r : Strip.Cell) := over ⟨r.1*S,r.2*S⟩ scale
def e₁ := (par.perp true).v
def e₂ := neg (par.perp false).v
def normalize (i : I) (a : Box) := times a (invert (radius i).v)

def image (l : ℕ) (i j : I) : Box :=
  let r := record l
  let d := fun k => entry (r.J k j)
  let dot := plus (times e₁ (d 3)) (times e₂ (d 4))
  let b := fun k => (ball r k).v
  let s := times (slab l) (invert (b 4))
  let c := if i.val < 3 then
      normalize i (plus (d i) (times (times (times (int 2) s) (b i)) dot))
    else if i = 3 then
      normalize 3 (plus (minus (times e₂ (d 3)) (times e₁ (d 4)))
        (times (times (times (int 3) s) (b 3)) dot))
    else normalize 4 (times (over (int 2) 100) dot)
  plus (int (delta i j)) c

def cap (a : Box) := max (-a.lo) a.hi
def rows (l : ℕ) (i : I) :=
  Strip.sum5 (fun j => cap (image l i j) * widths j) (· + ·)

def ok (l : ℕ) : Bool :=
  decide (0 < (ball (record l) 4).v.lo ∧
    ∀ i : I, 2000*rows l i ≤ 1999 * S * widths i)

theorem widths_pos (i : I) : 0 < (widths i:ℝ) := by
  exact_mod_cast (by decide : ∀ j : I, 0 < widths j) i

theorem entry_bound {a : Strip.Cell} {x : ℝ} (h : Strip.In a (x*scale)) :
    In (entry a) x := by
  apply rounded (by decide +kernel : (0:ℤ)<scale)
  all_goals
    rw [show x*S*↑scale = x*↑scale*S by ring]
    simp only [Int.cast_mul]
  · exact mul_le_mul_of_nonneg_right h.1 Boxes.positive.le
  · exact mul_le_mul_of_nonneg_right h.2 Boxes.positive.le

theorem normalize_bound {a : Box} {x : ℝ} (i : I) (h : In a x) :
    In (normalize i a) (x / units i) := by
  have hi : In (radius i).v (units i) := (radius_sound 0 i rfl).1
  rw [div_eq_mul_inv]
  exact h.mul (reciprocal hi ((by decide +kernel : ∀ k : I, 0 < (radius k).v.lo) i))

noncomputable section
def adjusted (u : U) (μ : ℝ) (x w : V) : V := fun i =>
  if i.val < 3 then (w i + 2*t μ x*unscale x i*projection u w)/units i
  else if i = 3 then
    ((val u FlipJet.q₂ * w 3 - val u FlipJet.q₁ * w 4) +
       3*t μ x*unscale x 3*projection u w)/units 3
  else ((2/100)*projection u w)/units 4

def matrix (u : U) (μ : ℝ) (x : V) (d : M) : M := fun i j =>
  (delta i j:ℝ) + adjusted u μ x (fun k => d k j) i

variable {u : U} {μ : ℝ} {x : V} {d : M} {l : ℕ}

theorem image_bound (hu : Host u) (fx : FlipJet.Mu u u = u)
    (ht : μ ∈ interval l) (hx : x ∈ domain (record l))
    (hd : Strip.Held (record l).J scale d) (hc : ok l = true) (i j : I) :
    In (image l i j) (matrix u μ x d i j) := by
  have hv (k : I) := entry_bound (hd k j)
  have hb (k : I) : In (ball (record l) k).v (unscale x k) := (ball_sound hx k rfl).1
  have h₁ : In e₁ (val u FlipJet.q₁) := ((par_sound hu fx x).perp true rfl).1
  have h₂ : In e₂ (val u FlipJet.q₂) := by
    have he : In (par.perp false).v (-val u FlipJet.q₂) := by
      rw [← val_neg]
      exact ((par_sound hu fx x).perp false rfl).1
    simpa only [e₂,neg_neg] using negative he
  have hh := (h₁.mul (hv 3)).add (h₂.mul (hv 4))
  have hs : In (times (slab l) (invert (ball (record l) 4).v)) (t μ x) := by
    rw [t,div_eq_mul_inv]
    exact (slab_sound ht).mul (reciprocal (hb 4) (of_decide_eq_true hc).1)
  have h2 : In (int 2) 2 := by simpa using exactInt 2
  have h3 : In (int 3) 3 := by simpa using exactInt 3
  have h4 : In (over (int 2) 100) (2/100) := by
    simpa using h2.div (by decide : (0:ℤ)<100)
  unfold image matrix
  apply (exactInt (delta i j)).add
  unfold adjusted
  split
  · exact normalize_bound i ((hv i).add (((h2.mul hs).mul (hb i)).mul hh))
  · split
    · exact normalize_bound 3 (((h₂.mul (hv 3)).sub (h₁.mul (hv 4))).add
        (((h3.mul hs).mul (hb 3)).mul hh))
    · exact normalize_bound 4 (h4.mul hh)

end
end TriOctagon.ABC.MetricTest
