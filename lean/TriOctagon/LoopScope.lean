module

public import TriOctagon.Bindings
public import TriOctagon.Snapshot

/-! GM05 §5. Keep passive observations separate from a law driving a
second triad. Witnesses of nonidentification are mathematical extensions. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LoopScope
open Readouts Loops Snapshot
variable {D O : Type} (F : Triad → Triad)

/-- The recorder may read the entire incoming record and remember it. -/
def listen (read : O → D → Triad → O) (word : ℕ → D) (q : Triad) (o : O) :
    ℕ → Triad × O
  | 0 => (q,o)
  | n+1 =>
    let v := listen read word q o n
    (F v.1, read v.2 (word n) v.1)

theorem passive (read : O → D → Triad → O) (word : ℕ → D) (q : Triad) (o : O)
    (n : ℕ) : (listen F read word q o n).1 = F^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [listen,Function.iterate_succ_apply']
    exact congrArg F ih

theorem no_response (read : O → D → Triad → O) (u v : ℕ → D) (q : Triad) (o : O)
    {a b : ℝ} (hab : a ≠ b) :
    ¬ ∃ decode : (ℕ → Triad) → ℝ,
      decode (fun n => (listen F read u q o n).1) = a ∧
      decode (fun n => (listen F read v q o n).1) = b := by
  rintro ⟨decode,h₁,h₂⟩
  simp only [passive] at h₁ h₂
  exact hab (h₁.symm.trans h₂)

theorem sign_record (x : Triad) : record (-x) = record x := by
  have h := (unit_record x (c:=-1) (by simp)).mpr (Or.inl (by norm_num))
  have e : Symmetry.rotate (-1) x = -x := by funext i; simp [Symmetry.rotate]
  rwa [e] at h

/-- Two laws agree on silence, and every one-step axial snapshot agrees.
At nonzero signal their actual registered outputs need not agree. -/
theorem unforced_agreement (sense : D → ℝ) (data : D) (q : Triad)
    (hs : sense data ≠ 0) (hq : F q ≠ 0) :
    ∃ G : D → Triad → Triad, (∀ d, sense d = 0 → G d = F) ∧
      (∀ d x, record (G d x) = record (F x)) ∧ G data q ≠ F q := by
  refine ⟨fun d x => if sense d = 0 then F x else -F x,
    fun d hd => by simp [hd], fun d x => ?_, ?_⟩
  · dsimp only
    split
    · rfl
    · exact sign_record _
  · dsimp only
    rw [ite_eq_right hs]
    intro e
    have he : (2:ℂ) • F q = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr e.symm
    exact hq ((smul_eq_zero.mp he).resolve_left (by norm_num))

/-- If the baseline account already balances and the carrier is empty,
that same source-only account cannot pay for a nonzero jump. -/
theorem extra_work {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0)
    {before after base : ℝ} (neutral : after-before = base) (external : ℝ) :
    after + energy L (launch a) - before = base + external ↔
    external = 270750001/40000000000000000*L*a^2 ∧ 0 < external := by
  have hp := (signed_cost hl ha).1
  have he := (launch_cost a L).1
  constructor
  · intro h; constructor <;> linarith only [neutral,he,h,hp]
  · intro h; linarith only [h.1,neutral,he]

/-- Even with fixed initial levels for both putative donors, the signed
energy equation permits an injective interval of nonnegative allocations. -/
def remaining (x y cost t : ℝ) : ℝ × ℝ := (x-t*cost, y-(1-t)*cost)

theorem continuum {L a : ℝ} (hl : 0 < L) (ha : a ≠ 0)
    {x y : ℝ} (hx : energy L (launch a) ≤ x) (hy : energy L (launch a) ≤ y) :
    let c := energy L (launch a)
    Function.Injective (remaining x y c) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, let r := remaining x y c t; 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1+r.2+c = x+y := by
  have hc := (signed_cost hl ha).1
  dsimp only
  constructor
  · intro s t h
    have he := congrArg Prod.fst h
    simp only [remaining] at he
    exact mul_right_cancel₀ hc.ne' (sub_right_inj.mp he)
  · intro t ht
    dsimp only [remaining]
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hc.le ht.2).trans hx),
      sub_nonneg.mpr ((mul_le_of_le_one_left hc.le (sub_le_self _ ht.1)).trans hy),by ring⟩

end TriOctagon.LoopScope
