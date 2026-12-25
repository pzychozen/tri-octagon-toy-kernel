module

public import TriOctagon.CaptureBounds
public import TriOctagon.CriticalSeed

/-! Strict self-inclusion, weighted contraction and uniqueness on the original
closed M3 box. The period-two orbit comes from the independent terminal proof. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CaptureTrap
open CaptureGrid CaptureSlope CaptureBounds
open EntranceReceipt (weights centers scale)
open BranchChart (q)
open Strip (V reflect)
open StripEndpoint (Up)
open Alternating (Model paper)
open Boxes (S)

/-- The norm of the difference with the exact saved weights. -/
def dist (x y : V) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |y i-x i| / ((weights i:ℝ)/scale)
def rate : ℝ := 4789/5000

variable {p : Model} {x y : V} {r : ℝ}

theorem measured (x y : V) (i : Fin 5) :
    |y i-x i| / ((weights i:ℝ)/scale) ≤ dist x y :=
  Finset.le_sup' (f:=fun j => |y j-x j| / ((weights j:ℝ)/scale)) (Finset.mem_univ i)

theorem distance_nonneg (x y : V) : 0 ≤ dist x y :=
  le_trans (div_nonneg (abs_nonneg _) (div_pos (wp 0) sc).le) (measured x y 0)

theorem near_dist (x y : V) : Near x y (dist x y / scale) := by
  intro i
  have hh := (div_le_iff₀ (div_pos (wp i) sc)).mp (measured x y i)
  convert hh using 1
  ring

theorem contract (h : ModelData p) (hx : Closed x) (hy : Closed y)
    (hn : Near x y r) (hr : 0 ≤ r) : Near (q p (q p x)) (q p (q p y)) (rate*r) := by
  have hs := mul_pos Boxes.pos Boxes.pos
  have ht : (0:ℝ) < ((S*S:ℤ):ℝ) := by exact_mod_cast hs
  intro i
  refine le_trans (along (on_both h) hs hx hy hn hr i) ?_
  have hh : (5000:ℝ) * (row twice i:ℝ) < 4789 * ((weights i:ℝ) * ((S*S:ℤ):ℝ)) :=
    by exact_mod_cast second i
  have hw : (row twice i:ℝ) ≤ (weights i:ℝ)*rate*((S*S:ℤ):ℝ) := by
    unfold rate
    linarith only [hh]
  apply (div_le_iff₀ ht).mpr
  convert mul_le_mul_of_nonneg_right hw hr using 1
  ring

theorem contraction (h : ModelData p) (hx : Closed x) (hy : Closed y) :
    dist (q p (q p x)) (q p (q p y)) ≤ rate * dist x y := by
  apply Finset.sup'_le
  intro i _
  apply (div_le_iff₀ (div_pos (wp i) sc)).mpr
  have ht := contract h hx hy (near_dist x y) (div_nonneg (distance_nonneg x y) sc.le) i
  convert ht using 1
  ring

theorem center_estimate (h : ModelData p) : Near center (q p (q p center)) (1/(30*scale)) := by
  intro i
  have hl : 30 * (centers i * (S:ℝ) - (returned.X i).lo * (scale:ℝ)) ≤ weights i * (S:ℝ) :=
    by exact_mod_cast (CaptureGrid.error i).1
  have hu : 30 * ((returned.X i).hi * (scale:ℝ) - centers i * (S:ℝ)) ≤ weights i * (S:ℝ) :=
    by exact_mod_cast (CaptureGrid.error i).2
  have hs := sc
  have hp := Boxes.positive
  have hh := center_twice h i
  rw [center,abs_le]
  constructor <;> field_simp <;> apply (mul_le_mul_iff_left₀ hp).mp <;>
    linarith only [hl,hu,mul_le_mul_of_nonneg_right hh.1 hs.le,mul_le_mul_of_nonneg_right hh.2 hs.le]

theorem interior (h : ModelData p) (hx : Closed x) : Up (q p (q p x)) := by
  have hh := contract h center_closed hx hx.near width_pos.le
  apply inside
  intro i
  refine (abs_sub_le _ (q p (q p center) i) _).trans ?_
  refine (add_le_add (hh i) (center_estimate h i)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wp i).le
  have hs := sc
  unfold width rate
  field_simp
  norm_num

theorem unique (h : ModelData p) (hx : Closed x) (hy : Closed y)
    (fx : q p (q p x) = x) (fy : q p (q p y) = y) : x = y := by
  have hc := contraction h hx hy
  rw [fx,fy,rate] at hc
  have hz : dist x y ≤ 0 := by linarith only [hc]
  funext i
  have hh := (div_le_iff₀ (div_pos (wp i) sc)).mp ((measured x y i).trans hz)
  rw [zero_mul] at hh
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hh)).symm

def Traps (p : Model) : Prop :=
    (∀ x, Closed x → Up (q p (q p x))) ∧
    (∀ x y, Closed x → Closed y → dist (q p (q p x)) (q p (q p y)) ≤ 4789/5000 * dist x y) ∧
    ∃ z, Up z ∧ q p (q p z) = z ∧ q p z = reflect z ∧ q p z ≠ z ∧
      ∀ y, Closed y → q p (q p y) = y → y = z

theorem trap {u : BranchChart.U} {m : ℝ} (h : StripCase.Seed u m) :
    Traps (paper u m (1/200)) := by
  have hp := h.params (μ:=1/200) (by norm_num [StripCase.window])
  have hb := StripEndpoint.bounds h
  obtain ⟨z,⟨hz,he⟩,_⟩ := hp.existsUnique
  have ht := StripEndpoint.endpoint_inside h hz he
  have hf : q (paper u m (1/200)) (q (paper u m (1/200)) z) = z := by
    rw [he,BranchChart.equivariant,he,Strip.involution]
  refine ⟨fun _ hx => interior hb hx,fun _ _ hx hy => contraction hb hx hy,
    z,ht,hf,he,?_,fun _ hy fy => unique hb hy (Closed.of_up ht) fy hf⟩
  intro he'
  have hu := congrFun (he.symm.trans he') 4
  have hv := (ht 4).1
  norm_num [BranchChart.reflect_coord,StripEndpoint.U,StripEndpoint.scaleM3] at hu hv
  linarith only [hu,hv]

theorem pinned : ∃! u : BranchChart.U,
    FlipArithmetic.Host u ∧ FlipJet.Mu u u = u ∧
    Traps (paper u (FlipArithmetic.val u FlipJet.m₁) (1/200)) := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := FlipJet.unique_host
  have hm := (FlipJet.host_model x).trans fx
  refine ⟨x,⟨hx,hm,trap (CriticalSeed.seed hx hm)⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact hu y ⟨hy,(FlipJet.host_model y).symm.trans fy⟩

end TriOctagon.CaptureTrap
