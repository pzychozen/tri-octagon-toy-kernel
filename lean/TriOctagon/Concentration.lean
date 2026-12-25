module

public import TriOctagon.AngularResidual

/-!
# CAP-03. Concentration, net recovery and receiver retention

Contractive observables use the norm of each slot in the *same* weighted
state. Intermediate external stock and intermediate receiver stock remain
different denominators.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Concentration

open Real Set AngularResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Slot (E : Type*) [NormedAddCommGroup E] where
  read : E → ℝ
  nonneg : ∀ x, 0 ≤ read x
  contract : ∀ x y, |read x - read y| ≤ ‖x-y‖

omit [InnerProductSpace ℝ E] in
theorem projected (p : Slot E) {v r : E} {ε : ℝ} (he : ‖v-r‖ ≤ ε) :
    p.read r - ε ≤ p.read v ∧ p.read v ≤ p.read r + ε := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((p.contract v r).trans he)
  constructor <;> linarith

theorem norm_slot {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : E →ₗ[ℝ] H) (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (x y : E) :
    |‖P x‖ - ‖P y‖| ≤ ‖x-y‖ := by
  exact (abs_norm_sub_norm_le (P x) (P y)).trans (by rw [← map_sub]; exact hp _)

def ε (a b κ : ℝ) := 4*a/κ + (b*(2*π)^3/3)/κ^2
def sufficient (a b q L : ℝ) :=
  max 1 (max (2*(4*a)/(q*L)) (√(2*(b*(2*π)^3/3)/(q*L))))

variable {a b κ q L : ℝ}

theorem tolerance (hq : 0 < q) (hl : 0 < L) (hk : sufficient a b q L ≤ κ) :
    ε a b κ ≤ q*L := by
  have hp : 0 < κ := lt_of_lt_of_le zero_lt_one ((max_le_iff.mp hk).1)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hk).2
  have hu : 4*a/κ ≤ q*L/2 := by
    rw [div_le_iff₀ hp]
    linarith [(div_le_iff₀ (mul_pos hq hl)).mp h₁]
  have hv : (b*(2*π)^3/3)/κ^2 ≤ q*L/2 := by
    rw [div_le_iff₀ (pow_pos hp 2)]
    linarith [(div_le_iff₀ (mul_pos hq hl)).mp (sqrt_le_iff.mp h₂).2]
  unfold ε
  linarith

theorem uniform (w : Window E a b κ) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    ‖w.v t‖ ≤ ε a b κ := by
  have h : area t ≤ 4 := by
    unfold area
    split_ifs <;> linarith [neg_one_le_cos t,cos_le_one t]
  apply (budget w ht).trans
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h w.ha) w.hk.le)
    (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2 3) w.hb) (by norm_num)) (sq_nonneg _))

theorem ratios {R K F Z H e a L : ℝ} (ha : 0 < a) (hl : 0 < L)
    (he : 0 ≤ e) (ht : e ≤ L/5)
    (hr : a*(2*L-e)^2 ≤ R) (hk : K ∈ Icc 0 (a*e^2))
    (hf : F ∈ Icc 0 (a*e^2)) (hz : Z ∈ Icc 0 F)
    (hh : H = R+K-F) :
    0 < R ∧ 0 < R+K ∧
    R/(R+K) ∈ Icc (80/81) 1 ∧ H/(R+K) ∈ Icc (80/81) 1 ∧
    Z/R ∈ Icc 0 (1/81) ∧ 4*a*L*(L-e) ≤ H := by
  have hp : 0 < 2*L-e := by linarith
  have hw := (mul_pos ha (pow_pos hp 2)).trans_le hr
  have hu := add_pos_of_pos_of_nonneg hw hk.1
  have hd : 81*(a*e^2) ≤ R := by
    apply le_trans _ hr
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) ha.le
  refine ⟨hw,hu,⟨?_,?_⟩,⟨?_,?_⟩,⟨div_nonneg hz.1 hw.le,?_⟩,?_⟩
  · rw [le_div_iff₀ hu]; linarith [hk.2]
  · rw [div_le_iff₀ hu]; linarith [hk.1]
  · rw [le_div_iff₀ hu]; linarith [hf.2,hk.1]
  · rw [div_le_iff₀ hu]; linarith [hf.1]
  · rw [div_le_iff₀ hw]; linarith [hf.2,hz.2]
  · linarith [hf.2,hk.1]

/-- A single solution observed in comparison angle. The common positive
factor restores the physical units of each squared external amplitude. -/
structure Account (E : Type*) [NormedAddCommGroup E] where
  U : ℝ → E
  H : ℝ → ℝ
  C : Slot E
  R : Slot E
  O : Slot E
  split : ∀ x, O.read x ^ 2 = C.read x ^ 2 + R.read x ^ 2
  scale : ℝ
  pos : 0 < scale
  constant : ∀ t, H t + scale*(O.read (U t))^2 = H 0

variable (A : Account E)

def receiver (s : ℝ) := A.scale * (A.R.read (A.U s))^2
def carrier (s : ℝ) := A.scale * (A.C.read (A.U s))^2
def out (s : ℝ) := A.scale * (A.O.read (A.U s))^2

omit [InnerProductSpace ℝ E] in
theorem decomposition (s : ℝ) : out A s = receiver A s + carrier A s := by
  rw [out,A.split,receiver,carrier]
  ring

omit [InnerProductSpace ℝ E] in
theorem net (s t : ℝ) : A.H t - A.H s = out A s - out A t := by
  unfold out
  linarith [A.constant s,A.constant t]

theorem certificate (w : Window E a b κ) (hq : 0 < q) (hu : q ≤ 1/5)
    (hl : 0 < L) (hk : sufficient a b q L ≤ κ) (ref : ℝ → E)
    (he : ∀ s, w.v s = A.U s - ref s)
    (hc : A.C.read (ref π) = 0) (hr : A.R.read (ref π) = 2*L)
    (hf : A.O.read (ref (2*π)) = 0) :
    0 < receiver A π ∧ 0 < out A π ∧
    receiver A π / out A π ∈ Icc (80/81) 1 ∧
    (A.H (2*π) - A.H π) / out A π ∈ Icc (80/81) 1 ∧
    receiver A (2*π) / receiver A π ∈ Icc 0 (1/81) ∧
    4*A.scale*L*(L-ε a b κ) ≤ A.H (2*π) - A.H π := by
  let e := ε a b κ
  have h (s : ℝ) (hs : s ∈ Icc 0 (2*π)) : ‖A.U s - ref s‖ ≤ e := he s ▸ uniform w hs
  have hπ := h π ⟨pi_pos.le,by linarith [pi_pos]⟩
  have ht := h (2*π) (right_mem_Icc.mpr (by positivity))
  have hp : 0 ≤ e := (norm_nonneg _).trans hπ
  have hm : e ≤ L/5 := (tolerance hq hl hk).trans
    ((mul_le_mul_of_nonneg_right hu hl.le).trans_eq (by ring))
  have h₁ := (projected A.R hπ).1
  have h₂ := (projected A.C hπ).2
  have h₃ := (projected A.O ht).2
  rw [hr] at h₁
  rw [hc,zero_add] at h₂
  rw [hf,zero_add] at h₃
  have ha := A.pos
  have hl₁ : A.scale*(2*L-e)^2 ≤ receiver A π :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h₁ 2) ha.le
  have hl₂ : carrier A π ≤ A.scale*e^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.C.nonneg _) h₂ 2) ha.le
  have hl₃ : out A (2*π) ≤ A.scale*e^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.O.nonneg _) h₃ 2) ha.le
  have hz : receiver A (2*π) ≤ out A (2*π) := by
    rw [decomposition]
    exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  rw [decomposition A π]
  exact ratios ha hl hp hm hl₁ ⟨mul_nonneg ha.le (sq_nonneg _),hl₂⟩
    ⟨mul_nonneg ha.le (sq_nonneg _),hl₃⟩ ⟨mul_nonneg ha.le (sq_nonneg _),hz⟩
    (by rw [net,decomposition A π]; rfl)

end TriOctagon.Concentration
