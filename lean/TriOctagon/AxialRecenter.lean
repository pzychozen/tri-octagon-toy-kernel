module

public import TriOctagon.AxialReverse

/-! A comparison calculation for Gamma. If the coordinate differences
are representable, the sign certificate applies to a single determinant. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid
open AxialLedger Readouts

private theorem small {q x y : ℝ} {m n : ℤ} {e f : ℕ}
    (hq : 0 < q) (hm : |m| ≤ 2^53) (hx : x = m * (2:ℝ)^e * q)
    (hy : y = n * (2:ℝ)^f * q) (hef : e ≤ f) (h : |x-y| ≤ |x|) : Grid q (x-y) := by
  let a := m - n*2^(f-e)
  have ha : x-y = (a:ℝ)*2^e*q := by
    rw [hx,hy]
    have heq : (2:ℝ)^f = 2^(f-e)*2^e := by rw [← pow_add,Nat.sub_add_cancel hef]
    unfold a
    rw [heq]
    push_cast
    ring
  refine ⟨a,e,?_,ha⟩
  rw [ha,hx,mul_assoc,mul_assoc,abs_mul (a:ℝ),abs_mul (m:ℝ)] at h
  have hp : 0 < |(2:ℝ)^e*q| := abs_pos.mpr (by positivity)
  have hle : |a| ≤ |m| := by exact_mod_cast le_of_mul_le_mul_right h hp
  exact hle.trans hm

def Close (q x y : ℝ) :=
  Grid q x ∧ Grid q y ∧ |x-y| ≤ |x| ∧ |x-y| ≤ |y|

theorem safe_sub {q x y : ℝ} (hq : 0 < q) (h : Close q x y) : Grid q (x-y) := by
  obtain ⟨⟨m,e,hm,hx⟩,⟨n,f,hn,hy⟩,ha,hb⟩ := h
  rcases le_total e f with hef|hfe
  · exact small hq hm hx hy hef ha
  rw [abs_sub_comm] at hb
  obtain ⟨k,g,hk,he⟩ := small hq hn hy hx hfe hb
  exact ⟨-k,g,by simpa, by rw [← neg_sub y x,he]; push_cast; ring⟩

def centered (R : ℝ → ℝ) (v : Tri) := diff R
  (R ((v 1).re - (v 0).re) * R ((v 2).im - (v 0).im))
  (R ((v 2).re - (v 0).re) * R ((v 1).im - (v 0).im))

theorem determinant (v : Tri) :
    gamma v = area (v 1 - v 0) (v 2 - v 0) := by
  simp [gamma,cA,cB,cC,area]
  ring

theorem sign_certificate {q : ℝ} {R : ℝ → ℝ} (h : Rounds q R) (v : Tri)
    (hx : ∀ i, Close q (v i).re (v 0).re)
    (hy : ∀ i, Close q (v i).im (v 0).im) :
    (0 < centered R v → 0 < gamma v) ∧ (centered R v < 0 → gamma v < 0) := by
  rw [determinant,centered,h.fixed (safe_sub h.pos (hx 1)),h.fixed (safe_sub h.pos (hy 2)),
    h.fixed (safe_sub h.pos (hx 2)),h.fixed (safe_sub h.pos (hy 1))]
  unfold area
  simp only [Complex.sub_re,Complex.sub_im,sub_pos,sub_neg]
  exact h.sign _ _

theorem bounded_inputs (i : Site) :
    Close quantum (witness i).re (witness 0).re ∧
    Close quantum (witness i).im (witness 0).im := by
  refine ⟨⟨(exact_inputs i).1,(exact_inputs 0).1,?_⟩,
    ⟨(exact_inputs i).2,(exact_inputs 0).2,?_⟩⟩ <;>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  all_goals rcases hi with rfl|rfl|rfl <;>
    norm_num [witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]

set_option exponentiation.threshold 1200 in
theorem recovered {R : ℝ → ℝ} (h : Rounds quantum R) :
    centered R witness = gamma witness := by
  have hx (i : Site) := h.fixed (safe_sub h.pos (bounded_inputs i).1)
  have hy (i : Site) := h.fixed (safe_sub h.pos (bounded_inputs i).2)
  rw [centered,hx,hy,hx,hy,true_sum,diff]
  have hp : Grid quantum (9*t^2) := ⟨9*2^49,969,by norm_num,by norm_num [t,quantum]⟩
  have hn : Grid quantum (5*t^2) := ⟨5*2^50,968,by norm_num,by norm_num [t,quantum]⟩
  have hq : Grid quantum (1/2^54) := ⟨2^52,968,by norm_num,by norm_num [quantum]⟩
  simp [witness,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
  convert h.fixed hq using 2
  rw [show 9*t*(2*t-t) = 9*t^2 by ring,show 5*t*(2*t-t) = 5*t^2 by ring,h.fixed hp,h.fixed hn]
  all_goals norm_num [t]

end TriOctagon.AxialGrid
