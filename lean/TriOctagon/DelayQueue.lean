module

public import TriOctagon.DrivenSite

/-! The delay line in coordinates of time remaining to arrival. A history
has a first slab B and a tail in the original history space H. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven
open PeriodicExchange
open scoped RealInnerProductSpace

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]


structure Delay (H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] where
  split : H ≃ₗᵢ[ℝ] Pair B H
  lag : H →ₗᵢ[ℝ] H
  causal : ∀ x, (split (lag x)).fst = 0
  stationary : ∀ x, lag (split.symm (WithLp.toLp 2 (0,x))) =
    split.symm (WithLp.toLp 2 (0,lag x))

namespace Delay
variable (d : Delay H B)

def Valid (u : H) := ∀ v, ⟪u,d.lag v⟫ = 0
def feed (a : B) := d.split.symm (WithLp.toLp 2 (a,0))
def shift (x : H) := d.split.symm (WithLp.toLp 2 (0,x))
def head (u : H) := (d.split u).fst
def advance (u : H) (a : B) := (d.split (u + d.lag (d.feed a))).snd

theorem no_lookahead (u : H) (a : B) :
    d.head (u + d.lag (d.feed a)) = d.head u := by
  rw [head,head,map_add,WithLp.add_fst,d.causal,add_zero]

theorem shift_inner (x y : H) : ⟪(d.split x).snd,y⟫ = ⟪x,d.shift y⟫ := by
  rw [← d.split.inner_map_map x (d.shift y),shift,d.split.apply_symm_apply]
  change _ = ⟪(d.split x).fst,(0:B)⟫ + ⟪(d.split x).snd,y⟫
  rw [inner_zero_right,zero_add]

theorem advance_valid {u : H} (hu : d.Valid u) (a : B) : d.Valid (d.advance u a) := by
  intro x
  have e : d.shift (d.lag x) = d.lag (d.shift x) := (d.stationary x).symm
  rw [advance,shift_inner,e,inner_add_left,hu,d.lag.inner_map_map,feed,shift,
    d.split.symm.inner_map_map]
  change 0 + (⟪a,(0:B)⟫ + ⟪(0:H),x⟫) = 0
  simp

theorem advance_work {u : H} (hu : d.Valid u) (a : B) :
    ‖d.head u‖^2 + ‖d.advance u a‖^2 = ‖u‖^2 + ‖a‖^2 := by
  have he : ‖d.feed a‖^2 = ‖a‖^2 := by
    rw [feed,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖^2 + ‖(0:H)‖^2 = _
    simp
  rw [← d.no_lookahead u a,head,advance,← WithLp.prod_norm_sq_eq_of_L2,
    LinearIsometryEquiv.norm_map,norm_add_sq_real,hu,LinearIsometry.norm_map,he,mul_zero,add_zero]

/-- Reconstruction of one slab of a history and proof of the exact delayed input law. -/
theorem reassemble (u : H) (a : B) :
    d.feed (d.head u) + d.shift (d.advance u a) = u + d.lag (d.feed a) := by
  rw [← d.no_lookahead u a,feed,head,shift,advance,← map_add]
  apply d.split.injective
  rw [d.split.apply_symm_apply]
  generalize d.split (u + d.lag (d.feed a)) = w
  change WithLp.toLp 2 (w.fst+0,0+w.snd) = w
  rw [add_zero,zero_add];rfl

/-- After n slabs, combine the initial line data and the finite input history.
The still occupied remainder is retained after the output history. -/
def history (a : ℕ → B) : ℕ → H
  | 0 => 0
  | n+1 => history a n + d.shift^[n] (d.feed (a n))

theorem history_eq (a : ℕ → B) (u : ℕ → H) (hs : ∀ n, u (n+1) = d.advance (u n) (a n))
    (n : ℕ) :
    d.history (fun k => d.head (u k)) n + d.shift^[n] (u n) =
      u 0 + d.lag (d.history a n) := by
  have ha (k : ℕ) (x y : H) : d.shift^[k] (x+y) = d.shift^[k] x + d.shift^[k] y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply',ih,shift]
      rw [← map_add]
      congr 1
      change WithLp.toLp 2 ((0:B),_) = WithLp.toLp 2 ((0:B)+(0:B),_)
      rw [add_zero]; rfl
  have hd (k : ℕ) (x : H) : d.shift^[k] (d.lag x) = d.lag (d.shift^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact (d.stationary _).symm
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history,history,Function.iterate_succ_apply,hs,add_assoc,← ha,
      d.reassemble,ha,hd,← add_assoc,ih,map_add,add_assoc]

end Delay
end TriOctagon.Driven
