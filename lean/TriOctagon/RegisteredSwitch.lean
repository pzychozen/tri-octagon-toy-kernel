module
public import TriOctagon.TrialSwitch
public import TriOctagon.Benchmark

/-! GM03 §6. Effects of the switch on the *same* reached Fourier state.
The two numerical thresholds below are conservative exact lower bounds
over all four registered tests at the original and doubled separation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CarrierSwitch
open Readouts Stores FourierBox GravityBox Benchmark Benchmark.Pose
open scoped ComplexConjugate

def registered (s : ℝ) : Prop :=
  s ∈ GravityBox.box ∧
    (FourierBox.residual (data parallel 1) s s = 0 ∨
     FourierBox.residual (data transverse 1) s s = 0 ∨
     FourierBox.residual (data parallel 2) s s = 0 ∨
     FourierBox.residual (data transverse 2) s s = 0)

theorem witnesses :
    ∀ p : Pose, ∀ r ∈ ({1,2} : Set ℝ),
      ∃! s, registered s ∧ FourierBox.residual (data p r) s s = 0 := by
  intro p r hr
  have ha : ∃! s, s ∈ GravityBox.box ∧ FourierBox.residual (data p r) s s = 0 := by
    rcases hr with h | h
    · change r = 1 at h
      subst r
      cases p
      · exact start_parallel.1
      · exact start_transverse.1
    · change r = 2 at h
      subst r
      cases p
      · exact doubled_parallel.1
      · exact doubled_transverse.1
  obtain ⟨s,⟨hs,he⟩,hu⟩ := ha
  refine ⟨s,⟨⟨hs,?_⟩,he⟩,fun t h => hu t ⟨h.1.1,h.2⟩⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;> cases p <;> tauto

theorem away {s : ℝ} (hs : registered s) :
    49/50 < nextStore 1 s ∧ 1/1250 < |s-1| := by
  rw [nextStore,lt_abs]
  rcases hs with ⟨hb,h|h|h|h⟩
  · obtain ⟨hl,hu⟩ := start_parallel.2.2 s hb h
    exact ⟨by linarith,Or.inl (by linarith)⟩
  · obtain ⟨hl,hu⟩ := start_transverse.2.2 s hb h
    exact ⟨by linarith,Or.inr (by linarith)⟩
  · obtain ⟨hl,hu⟩ := doubled_parallel.2.2 s hb h
    exact ⟨by linarith,Or.inr (by linarith)⟩
  · obtain ⟨hl,hu⟩ := doubled_transverse.2.2 s hb h
    exact ⟨by linarith,Or.inr (by linarith)⟩


/-- Independent of the common unit phase, every registered Fourier
direction has innovation strictly inside (-1/2,1/2). -/
theorem innovation_half {s : ℝ} (hs : s ∈ GravityBox.box) {c : ℂ} (hc : ‖c‖ = 1) :
    |Lens.innovation (fun i => c * path s i)| < 1/2 := by
  have ht (i : ZMod 3) : ‖c * path s i‖ < 1 := by
    rw [norm_mul,hc,one_mul,Direction.radius hs]
    exact (Direction.radii hs i).2
  let z : Triad := fun i => c * path s i
  have hb : |Lens.cubic z| < 1 := by
    refine lt_of_le_of_lt (Complex.abs_im_le_norm (z 0 * conj (z 1) * z 2)) ?_
    rw [norm_mul,norm_mul,Complex.norm_conj]
    refine lt_of_le_of_lt (mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ht 2).le) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ht 1).le) (ht 0)
  change |Lens.innovation z| < _
  rw [Lens.innovation,abs_div,abs_of_pos (by positivity : 0 < 1 + |Lens.cubic z|),
    div_lt_iff₀ (by positivity)]
  linarith

/-- Identify the observer memory with the proposed store at the reached
state, then apply the actual 1/100 innovation update. The proposed
unloaded store remains fixed while the observer value strictly drops. -/
theorem ema_gap {s S z L : ℝ} (hs : registered s)
    (hoff : Stores.residual 0 S (nextStore 1 s) z L = 0)
    {c : ℂ} (hc : ‖c‖ = 1) :
    3/625 < nextStore (nextStore 1 s) z -
      Lens.advance (nextStore 1 s) (fun i => c * path s i) := by
  rw [(Switch.persistent hoff).2,Lens.advance]
  linarith [(away hs).1,(abs_lt.mp (innovation_half hs.1 hc)).2]

theorem gap_formula {s l : ℝ} {x : Triad} (h : Switch.Matches (path s) x (Direction.control s l) s)
    (i : ZMod 3) :
    ‖x i - Direction.control s l i‖ = 2*|s-1| * ‖Direction.control s l i - path s i‖ := by
  have he : x - Direction.control s l = (2*(s-1)) • (Direction.control s l - path s) := by
    rw [show 2*(s-1) = (2*s-1)-1 by ring,sub_smul,one_smul,← h]
    abel
  change ‖(x - Direction.control s l) i‖ = _
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rfl

theorem channel_gap {s l : ℝ} {x : Triad} (hs : registered s)
    (h : Switch.Matches (path s) x (Direction.control s l) s) (i : ZMod 3) :
    5561/125000000 < ‖x i - Direction.control s l i‖ := by
  rw [gap_formula h]
  have ht := mul_lt_mul_of_pos_left (away hs).2 (by norm_num : (0:ℝ)<2)
  have hu := Direction.component hs.1 l i
  exact lt_of_eq_of_lt (by norm_num : (5561:ℝ)/125000000 = 2*(1/1250)*(5561/200000))
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (by norm_num))
      (mul_le_mul_of_nonneg_left hu.le (by positivity)))


theorem disjoint_readings {s l : ℝ} {x : Triad} (hs : registered s)
    (h : Switch.Matches (path s) x (Direction.control s l) s)
    (i : ZMod 3) (v : ℂ) :
    5561/250000000 < ‖x i - v‖ ∨
    5561/250000000 < ‖Direction.control s l i - v‖ := by
  have hu := dist_triangle (x i) v (Direction.control s l i)
  rw [dist_comm v,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hu
  have hd := channel_gap hs h i
  by_cases hbad : 5561/250000000 < ‖x i - v‖
  · exact Or.inl hbad
  · exact Or.inr (by linarith)

/-- This covers arbitrary auxiliary state and non-feedback readouts,
without assuming any particular initialization of their own histories. -/
theorem observer_gap {D : Type*} (read : Triad → D → Triad × D)
    {s : ℝ} (hs : registered s) (l : ℝ)
    (passive : ∀ d, (read (path s) d).1 = Direction.control s l)
    {S z W : ℝ} (hoff : Stores.residual 0 S (nextStore 1 s) z W = 0)
    (d : D) (i : ZMod 3) :
    5561/125000000 < ‖advance (path s) (Direction.control s l) z i -
      (read (path s) d).1 i‖ := by
  have fresh : Stores.residual 0 S 1 1 W = 0 := by simp [Stores.residual]
  obtain ⟨e,h⟩ := Switch.matched (path s) (Direction.control s l) hoff fresh
  rw [e] at h
  rw [passive]
  exact channel_gap hs h i


open PeriodicExchange Driven Set

def fromSlots (q : Six) : Triad := fun i =>
  if i = 0 then ⟨q 0,q 3⟩ else if i = 1 then ⟨q 1,q 4⟩ else ⟨q 2,q 5⟩

theorem slots_inverse (x : Triad) : fromSlots (slots x) = x := by
  funext i
  fin_cases i <;> rfl

variable {L : ℝ} [Fact (0 < L)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem receiver_gap {K : Waves L →ₗᵢ[ℝ] V} {c ε η g scale δ α β S s z W h l : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : registered s)
    (hoff : Stores.residual 0 S (nextStore 1 s) z W = 0)
    {p r : Field L} {u : ℝ → Sample L} {b a : Trace h V} {y : Two}
    (hu : (sending K 0 c ε η g scale δ 0 0).Evolution
      (prepare α β (slots (Direction.control s l)) y p r) b u a)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    receiverZ β (u t) = y ∧
      ∀ i : ZMod 3, 5561/125000000 <
        ‖advance (path s) (Direction.control s l) z i - fromSlots (nativeX α (u t)) i‖ := by
  have hq := unpack hα hβ (slots (Direction.control s l)) y p r
  have hx : nativeX α (u t) = slots (Direction.control s l) := by
    rw [off hu ht]
    exact hq.1
  rw [hx,slots_inverse]
  refine ⟨?_,?_⟩
  · rw [off hu ht]
    exact hq.2.1
  · have fresh : Stores.residual 0 S 1 1 W = 0 := by simp [Stores.residual]
    obtain ⟨e,h⟩ := Switch.matched (path s) (Direction.control s l) hoff fresh
    rw [e] at h
    exact channel_gap hs h

end TriOctagon.CarrierSwitch
