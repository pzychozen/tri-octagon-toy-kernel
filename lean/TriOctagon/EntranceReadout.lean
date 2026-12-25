module

public import TriOctagon.EntranceTail

/-! Exact first native update and the signed readouts of the captured cycle. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EntranceReadout
open Strip StripGraph StripNewton StripCase StripEndpoint Alternating Readouts Symmetry
open Filter Topology

def gain (p : Model) (i : Site) := 2/5 + (p.k i - 1)/20
def first (p : Model) (i : Site) := (gain p i : ℂ) * Magnetic.input i

variable {p : Model} {u : BranchChart.U} {m μ : ℝ} {z : V}

theorem positive (i : Site) : 0 < gain (paper u m μ) i := by
  simp only [gain,paper]
  split_ifs <;> norm_num

theorem first_pre (u : BranchChart.U) (m μ : ℝ) :
    let p := paper u m μ
    Native.pre p.ε p.g p.k Magnetic.input = first p := by
  funext i
  simp only [Native.pre,Magnetic.input_unit,Graph.lap_total,Magnetic.input_sum,first,gain,paper]
  push_cast
  ring

theorem first_live (u : BranchChart.U) (m μ : ℝ) :
    regular (paper u m μ) Magnetic.input := by
  intro i
  rw [first_pre,first]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (positive i).ne')
    (norm_ne_zero_iff.mp (by rw [Magnetic.input_unit]; norm_num))

theorem initial_step (u : BranchChart.U) (m μ : ℝ) :
    F (paper u m μ) Magnetic.input = first (paper u m μ) := by
  let p := paper u m μ
  have h (i : Site) : (3:ℕ) • ((first p i).arg : Real.Angle) = 0 := by
    rw [first,Complex.arg_ofReal_mul (positive i), ← Complex.arg_pow_coe_angle,Magnetic.input_cube]
    simp
  have hp (i j : Site) : Native.pair (first p i) (first p j) = 0 := by
    rw [Symmetry.pair_angle,smul_sub,h,h,sub_self]
    simp
  rw [F,Native.step,first_pre]
  funext i
  change Native.sync p.l (first p) i = first p i
  simp [Native.sync,Native.kick,hp]

theorem initial_gauge (h : Seed u m) (w : window μ) :
    let p := paper u m μ
    0 < (anchor p Magnetic.input).im ∧ 0 < (anchor p (F p Magnetic.input)).im := by
  have hp := h.params w
  have h₁ := (hp.u 1).2
  have h₂ := (hp.u 2).1
  have h₃ : (2:Site) ≠ 0 := by decide
  have h₄ : (2:Site) ≠ 1 := by decide
  norm_num [host,tight,Boxes.S,h₃,h₄,paper] at h₁ h₂
  have hs : 0 < Real.sqrt 3 := by positivity
  dsimp only
  rw [initial_step,BranchChart.on_plane,BranchChart.on_plane]
  norm_num [BranchChart.dot,first,gain,Magnetic.input,paper,h₃,h₄]
  constructor
  · linarith only [mul_lt_mul_of_pos_right (show u 1 < u 2 by linarith only [h₁,h₂]) hs]
  · have e := mul_lt_mul_of_pos_right (show u 1 < 16/10 by linarith only [h₁]) hs
    have f := mul_lt_mul_of_pos_right (show 2 < u 2 by linarith only [h₂]) hs
    linarith only [hs,e,f]

def areaBox (i j : Site) := Boxes.minus (Boxes.times (xr full i).v (xi full j).v)
  (Boxes.times (xr full j).v (xi full i).v)

theorem area_bound (hp : Parameters p) (hz : z ∈ domain) (i j : Site) :
    Boxes.In (areaBox i j) (area (input p z i) (input p z j)) := by
  have hr (k : Site) := ((hp.fullInput hz).real k (by rfl)).1
  have hi (k : Site) := ((hp.fullInput hz).imag k (by rfl)).1
  exact ((hr i).mul (hi j)).sub ((hr j).mul (hi i))

theorem signs (hp : Parameters p) (hz : z ∈ domain) :
    0 < wx (input p z) ∧ 0 < wy (input p z) ∧ gamma (input p z) < 0 := by
  have ha := area_bound hp hz 1 2
  have hb := area_bound hp hz 2 0
  have hc := area_bound hp hz 0 1
  have hx := StripJet.positive_of ((hb.add hb).sub (ha.add hc)) (by decide +kernel)
  have hy := StripJet.positive_of (hc.sub ha) (by decide +kernel)
  have hh := StripJet.positive_of (ZInterval.negative ((ha.add hb).add hc)) (by decide +kernel)
  refine ⟨?_,?_,neg_pos.mp hh⟩
  · unfold wx cA cB cC
    linarith only [hx]
  · exact div_pos (mul_pos (by positivity) hy) (by norm_num)

theorem flips (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) {b : ℂ} (hb : ‖b‖ = 1) :
    let x := input p z
    0 < wx (rotate b x) ∧ 0 < wy (rotate b x) ∧ gamma (rotate b x) < 0 ∧
    wx (rotate b (F p x)) < 0 ∧ wy (rotate b (F p x)) < 0 ∧ 0 < gamma (rotate b (F p x)) := by
  have hn : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq,hb,one_pow]
  obtain ⟨hx,hy,hg,_⟩ := common_phase (input p z) b hn
  obtain ⟨hx',hy',hg',_⟩ := common_phase (F p (input p z)) b hn
  obtain ⟨_,_,_,ha,hc,hd⟩ := (cycle hp hz he).reversal
  obtain ⟨hu,hv,hw⟩ := signs hp hz
  dsimp only
  unfold rotate
  rw [hx,hy,hg,hx',hy',hg',ha,hc,hd]
  exact ⟨hu,hv,hw,neg_neg_of_pos hu,neg_neg_of_pos hv,neg_pos.mpr hw⟩

/-- Specialization to the paper's exact Fourier vector. This theorem names
the outstanding propagation hypothesis at update 300 explicitly. -/
theorem repaired (h : Seed u m)
    (ha : anchor (paper u m (1/200)) ((F (paper u m (1/200)))^[300] Magnetic.input) ≠ 0)
    (hx : EntranceBox.X300 (BranchChart.proj u
      (gauge (paper u m (1/200)) ((F (paper u m (1/200)))^[300] Magnetic.input)))) :
    let p := paper u m (1/200)
    Up (BranchChart.proj u (gauge p ((F p)^[301] Magnetic.input))) ∧
    ∃ z : V, z ∈ domain ∧ BranchChart.q p z = reflect z ∧ Up z ∧ Exchanged p (input p z) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[301+2*n] Magnetic.input) atTop (𝓝 (rotate c (input p z))) ∧
      Tendsto (fun n : ℕ => (F p)^[302+2*n] Magnetic.input) atTop (𝓝 (rotate c (F p (input p z)))) :=
  EntranceBox.capture h Magnetic.input ha hx

end TriOctagon.EntranceReadout
