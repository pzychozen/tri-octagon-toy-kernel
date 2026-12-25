module

public import TriOctagon.AreaFibre

/-! Which part of the real Gram matrix can be dropped when forecasting?
An optional test of the passive observation model. No native changes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AreaFibre
open AxialLedger Native Symmetry Readouts Coherence
open scoped ComplexConjugate

def Summary (x y : Tri) : Prop := A y = A x ∧ ∀ i, S y i i = S x i i
def Separated (x : Tri) := ∀ i j, i ≠ j → A x i j ≠ 0

variable {x y : Tri}
theorem full_reading : A y = A x ∧ S y = S x ↔ raw y = raw x := by
  have hr (v : Tri) (i j : Site) : (raw v i j).re = S v i j := by
    simp [raw,S]
  have hi (v : Tri) (i j : Site) : (raw v i j).im = -A v i j := by
    simp [raw,A,area]; ring
  constructor
  · rintro ⟨ha,hs⟩
    funext i j
    apply Complex.ext
    · rw [hr,hr,hs]
    · rw [hi,hi,ha]
  · intro h
    constructor
    · funext i j
      exact neg_injective (by rw [← hi,← hi,h])
    · funext i j
      rw [← hr,← hr,h]

/-- Squaring the expansion of the third vector in the first two. -/
theorem third (x : Tri) (i j k : Site) :
    S x k k * A x i j ^ 2 = S x i i * A x k j ^ 2 + S x j j * A x i k ^ 2 +
      2 * A x k j * A x i k * S x i j := by
  simp only [A,area,S,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem mixed_entry (h : Summary x y) (i j k : Site)
    (hk : A x k j ≠ 0) (hi : A x i k ≠ 0) : S y i j = S x i j := by
  have a := third y i j k
  rw [h.1,h.2 k,h.2 i,h.2 j,third x] at a
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hk) hi)
    (add_left_cancel a.symm)

theorem recover_all (h : Summary x y) (hx : Separated x) : raw y = raw x := by
  refine full_reading.mp ⟨h.1,?_⟩
  funext i j
  by_cases e : i = j
  · subst j; exact h.2 i
  obtain ⟨k,hk,hi⟩ := (by decide : ∀ i j : Site, ∃ k, k ≠ j ∧ i ≠ k) i j
  exact mixed_entry h i j k (hx k j hk) (hx i k hi)

theorem predict (h : Summary x y) (hx : Separated x) (ε g l : ℝ) (w : Wells 3)
    (hv : ∀ i, pre ε g w x i ≠ 0) : raw (step ε g l w y) = raw (step ε g l w x) := by
  obtain ⟨c,hc,rfl⟩ := unit_link (recover_all h hx)
  rw [step_rotate ε g l w x hc hv]
  exact raw_rotate _ hc

/-- Repeating a real direction removes one of the constraints. -/
def pair (s : ℝ) : Tri := fun i => if i = 1 then ⟨s,1⟩ else 1

theorem repeat_summary : Summary (pair 1) (pair (-1)) := by
  constructor
  · funext i j
    unfold A pair
    split_ifs <;> norm_num [area]
  · intro i
    unfold S pair
    split_ifs <;> norm_num

theorem channel_power (s ε g l : ℝ) (w : Wells 3) (hw : w 0 = 1) :
    ‖step ε g l w (pair s) 0‖^2 = (1+g*(s-1))^2+g^2 := by
  rw [norm_step]
  norm_num [pre,lap,hw,pair,show (-1:Site) ≠ 1 by decide,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem repeat_gap (ε g l : ℝ) (w : Wells 3) (hw : w 0 = 1) :
    ‖step ε g l w (pair 1) 0‖^2 - ‖step ε g l w (pair (-1)) 0‖^2 = 4*g*(1-g) := by
  rw [channel_power _ _ _ _ _ hw,channel_power _ _ _ _ _ hw]
  ring

theorem no_forecast (ε g l : ℝ) (w : Wells 3) (hw : w 0 = 1) (hg : 0 < g) (ht : g < 1) :
    ¬ ∃ f : Mat → (Site → ℝ) → ℝ, ∀ v : Tri,
      f (A v) (fun i => S v i i) = ‖step ε g l w v 0‖^2 := by
  rintro ⟨f,h⟩
  have ha := repeat_gap ε g l w hw
  rw [← h,← h,repeat_summary.1,funext repeat_summary.2,sub_self] at ha
  exact (ne_of_gt (mul_pos (mul_pos (by norm_num) hg) (sub_pos.mpr ht))) ha.symm

end TriOctagon.AreaFibre
