module
public import TriOctagon.LoopWitness

/-! GM05. A reversible funding check for a prescribed sequence of mean
impulses. A ledger tests sufficiency of a reserve, without selecting a donor. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LoopScope
open Readouts Loops Shell Equivariance

theorem real_zero :
    let x : Triad := fun _ => 1
    W x = 0 ∧ W (Bearings.phaseStep x) = 0 ∧
      intensity (Bearings.phaseStep x) - intensity x = 1/50000000 := by
  intro x
  have hx : NPC.flip x = x := by funext i; simp [NPC.flip,x]
  have hf : mirror (Bearings.phaseStep x) = Bearings.phaseStep x :=
    (NPC.flip_step _).symm.trans (congrArg Bearings.phaseStep hx)
  have h := mirror_signed (Bearings.phaseStep x)
  rw [hf] at h
  have hx' : wx (Bearings.phaseStep x) = 0 := by linarith [h.1]
  have hy' : wy (Bearings.phaseStep x) = 0 := by linarith [h.2.1]
  refine ⟨?_,?_,intensity_drift _⟩
  · rw [W,(readouts _).1]
    simp [wx,wy,cA,cB,cC,Readouts.area,x]
  · rw [W,(readouts _).1,hx',hy']
    rfl

/-- Even allowing an arbitrary signed coefficient, native intensity
alone cannot balance every empty impulse. -/
theorem no_intensity_donor {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0) :
    ¬ ∃ α : ℝ, ∀ x : Triad, let y := Bearings.phaseStep x
      α/2 * (intensity y - intensity x) + energy L (jump a 0 (W x) (W y)) = 0 := by
  rintro ⟨α,h⟩
  have he := h (fun _ => 1)
  dsimp only at he
  rw [real_zero.1,real_zero.2.1,real_zero.2.2] at he
  have hz : α = 0 := by simpa [jump,lift,energy,dot] using he
  have hf := h Magnetic.input
  dsimp only at hf
  rw [hz,zero_div,zero_mul,zero_add,(fourier a).2] at hf
  exact (signed_cost hl ha).1.ne' hf

def signedWork (L : ℝ) (j : ℕ → Point) (n : ℕ) : ℝ :=
  let d := j (n+1)-j n
  L*(dot (j n) d + dot d d / 2)

/-- No intervening exchange changes the means in this accounting test. -/
def Funds (L B : ℝ) (j : ℕ → Point) (b : ℕ → ℝ) : Prop :=
  b 0 = B ∧ ∀ n, 0 ≤ b n ∧ b (n+1) + signedWork L j n = b n

theorem work_change (L : ℝ) (j : ℕ → Point) (n : ℕ) :
    signedWork L j n = energy L (j (n+1)) - energy L (j n) := by
  simp only [signedWork,means,add_sub_cancel]

theorem required {L B : ℝ} {j : ℕ → Point} {b : ℕ → ℝ} (hb : Funds L B j b)
    (n : ℕ) : b n + energy L (j n) = B + energy L (j 0) := by
  induction n with
  | zero => rw [hb.1]
  | succ n ih =>
    have h := (hb.2 n).2
    rw [work_change] at h
    linarith

theorem reserve_iff (L B : ℝ) (j : ℕ → Point) :
    (∃! b, Funds L B j b) ↔ ∀ n, energy L (j n) - energy L (j 0) ≤ B := by
  constructor
  · rintro ⟨b,hb,_⟩ n
    linarith [required hb n,(hb.2 n).1]
  · intro h
    refine ⟨fun n => B + energy L (j 0) - energy L (j n),⟨by simp,fun n => ?_⟩,?_⟩
    · dsimp only
      rw [work_change]
      constructor <;> linarith [h n]
    · intro b hb
      funext n
      exact eq_sub_of_add_eq (required hb n)


/-- Under the stated mean-preserving interjump premise, the initial
common offset is unchanged through every impulse. -/
theorem preserves_offset {a β : ℝ} {z : ℕ → Triad} {j : ℕ → Point}
    (init : j 0 = lift a (W (z 0)) + common β)
    (hj : ∀ n, j (n+1) = jump a (j n) (W (z n)) (W (z (n+1)))) (n : ℕ) :
    j n = lift a (W (z n)) + common β := by
  induction n with
  | zero => exact init
  | succ n ih => rw [hj,ih,offset]

theorem matched_reserve {a β : ℝ} {z : ℕ → Triad} {j : ℕ → Point}
    (init : j 0 = lift a (W (z 0)) + common β)
    (hj : ∀ n, j (n+1) = jump a (j n) (W (z n)) (W (z (n+1)))) (L B : ℝ) :
    (∃! b, Funds L B j b) ↔
      ∀ n, L*a^2/3*(dot (W (z n)) (W (z n))-dot (W (z 0)) (W (z 0))) ≤ B := by
  rw [reserve_iff]
  apply forall_congr'
  intro n
  rw [preserves_offset init hj n,init,split (horizontal _),split (horizontal _)]
  ring_nf

/-- An empty launch followed by an exact withdrawal. The two costs sum
to zero, yet the initial reserve must pay the full outgoing jump. -/
def pulse (a : ℝ) (n : ℕ) := if n = 1 then launch a else (0:Point)

theorem pulse_funding {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0) (B : ℝ) :
    signedWork L (pulse a) 0 + signedWork L (pulse a) 1 = 0 ∧
    ((∃! b, Funds L B (pulse a) b) ↔ 270750001/40000000000000000*L*a^2 ≤ B) := by
  have h : energy L 0 = 0 := by simp [energy,dot]
  rw [work_change,work_change,reserve_iff,← (launch_cost a L).1]
  constructor
  · simp [pulse,h]
  · constructor
    · intro h₁
      simpa [pulse,h] using h₁ 1
    · intro h₁ n
      by_cases he : n = 1
      · simpa [pulse,h,he] using h₁
      · simpa [pulse,h,he] using (signed_cost hl ha).1.le.trans h₁

end TriOctagon.LoopScope
