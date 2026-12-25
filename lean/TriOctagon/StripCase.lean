module

public import TriOctagon.StripFix

/-! Specialize the direct undivided proof to the accepted host and spectral data.
These are external M2 premises at their original exact binary endpoints. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripCase
open Strip StripGraph StripNewton Alternating Filter Topology
open scoped ComplexConjugate

def hostM2 (i : Site) : Cell :=
  if i = 0 then
    (2746506899633144975922437652383657554064415355231516277457403369502526321,
     2746506899633144975922437652383657554064415355231516277457408965418487009)
  else if i = 1 then
    (2779994508503102012323843608909291999796551920661196105857761119644438897,
     2779994508503102012323843608909291999796551920661196105857766750863294427)
  else
    (3685536918236106320738734704200624109334037130338038687283403968758609150,
     3685536918236106320738734704200624109334037130338038687283410032225386974)

def mM2 : Cell :=
  (765768039478767936709419818810270743174535301523687382763000020822646929,
   765768039478767936709419818828704528835657811186568803276201876645429508)

def Seed (u : BranchChart.U) (m : ℝ) : Prop :=
  (∀ i, In (hostM2 i) (u i * T)) ∧ In mM2 (m * T)
def window (μ : ℝ) := 4999/10^6 ≤ μ ∧ μ ≤ 1/200

theorem convertBox {b : Boxes.Box} {t : Cell} {x : ℝ}
    (h : In t (x*T))
    (hc : b.lo*T ≤ t.1*Boxes.S ∧ t.2*Boxes.S ≤ b.hi*T) : Boxes.In b x := by
  have hp : (0:ℝ) < T := by norm_num [T]
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> rw [mul_right_comm x]
  · exact le_trans (by exact_mod_cast hc.1 : (b.lo:ℝ)*T ≤ t.1*(Boxes.S:ℝ))
      (mul_le_mul_of_nonneg_right h.1 Boxes.positive.le)
  · exact le_trans (mul_le_mul_of_nonneg_right h.2 Boxes.positive.le)
      (by exact_mod_cast hc.2 : (t.2:ℝ)*Boxes.S ≤ b.hi*(T:ℝ))

variable {u : BranchChart.U} {m μ : ℝ} {p : Model} {z : V}

theorem Seed.params (h : Seed u m) (hμ : window μ) : Parameters (paper u m μ) := by
  refine ⟨fun i => convertBox (h.1 i) ?_,fun i => ?_,?_,?_,rfl⟩
  · exact (by decide +kernel : ∀ j : Site, (host j).lo*T ≤ (hostM2 j).1*Boxes.S ∧
      (hostM2 j).2*Boxes.S ≤ (host j).hi*T) i
  · simp only [well,paper]
    split_ifs <;> norm_num [Boxes.In,Boxes.S,Boxes.int,billion]
  · have hm : Boxes.In (tight 433409350896376) m := convertBox h.2 (by decide +kernel)
    have hr := ZInterval.reciprocal hm (by decide +kernel)
    have hlo : 2307287551/10^9 < m⁻¹ := by
      norm_num [Boxes.In,tight,ZInterval.invert,Boxes.S] at hr
      linarith only [hr.1]
    have hhi : m⁻¹ < 2307287552/10^9 := by
      norm_num [Boxes.In,tight,ZInterval.invert,Boxes.S] at hr
      linarith only [hr.2]
    norm_num [paper,lam,Boxes.In,billion,Boxes.S,one_div]
    constructor <;> linarith only [hlo,hhi,hμ.1,hμ.2]
  · norm_num [paper,Boxes.In,Boxes.S,onsite,billion]

theorem host_pos (h : Parameters p) (i : Site) : 0 < p.u i :=
  StripJet.positive_of (h.u i) ((by decide +kernel : ∀ j : Site, 0 < (host j).lo) i)

theorem plane (p : Model) (hp : 0 < p.u 0) (z : V) : (anchor p (input p z)).im = 0 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal hp
  rw [BranchChart.on_plane]
  simp only [BranchChart.dot,input,BranchChart.slice] at h₁ h₂ ⊢
  linear_combination z 3 * h₁ + z 4 * h₂

theorem positive (h : Parameters p) (hz : z ∈ domain) : Positive p (input p z) := by
  have hx (i : Site) : 0 < (input p z i).re :=
    StripJet.positive_of (((h.fullInput hz).real i (by rfl)).1)
      ((by decide +kernel : ∀ j : Site, 0 < (xr full j).v.lo) i)
  refine ⟨(anchor p (input p z)).re,?_,Complex.ext rfl (plane p (host_pos h 0) z)⟩
  rw [anchor,Complex.re_sum]
  exact Finset.sum_pos (fun i _ => by simpa using mul_pos (host_pos h i) (hx i)) Finset.univ_nonempty

theorem denom_ne (h : Parameters p) (hz : z ∈ domain) : anc p z ≠ 0 := by
  have ht := StripJet.positive_of (((h.fullInput hz).denom nonsingular.2).1)
    (by decide +kernel)
  intro he
  simp [he] at ht

theorem cycle (h : Parameters p) (hz : z ∈ domain) (he : BranchChart.q p z = reflect z) :
    Exchanged p (input p z) :=
  BranchChart.exchange (host_pos h 0) (positive h hz) (h.fullInput hz).live (denom_ne h hz)
    he (Or.inr (StripJet.positive_of (chart_in hz 4) (by decide +kernel)).ne')

theorem derivative (h : Parameters p) (hz : z ∈ domain) (he : BranchChart.q p z = reflect z) :
    ∃ d : M, HasFDerivAt (BranchChart.q p ∘ BranchChart.q p) (J d) z ∧
      ‖changed d‖ < 9601/10000 := by
  obtain ⟨d,hd,hb⟩ := (h.fullInput hz).derivative_box
  exact ⟨d,(twice he (Eventually.of_forall fun _ => BranchChart.equivariant _ _) hd).2,
    similarity hb⟩

theorem paper_cycle (h : Seed u m) (hμ : window μ) :
    let p := paper u m μ
    ∃! z : V, z ∈ domain ∧ BranchChart.q p z = reflect z ∧
      Exchanged p (input p z) ∧
      (∃ d : M, HasFDerivAt (BranchChart.q p ∘ BranchChart.q p) (J d) z ∧
        ‖changed d‖ < 9601/10000) ∧
      ∀ᶠ y in 𝓝 z, Tendsto (fun n : ℕ => (BranchChart.q p ∘ BranchChart.q p)^[n] y)
        atTop (𝓝 z) := by
  have hp := h.params hμ
  obtain ⟨x,⟨hx,hx'⟩,hu⟩ := hp.existsUnique
  exact ⟨x,⟨hx,hx',cycle hp hx hx',derivative hp hx hx',(hp.fullInput hx).attraction hx'⟩,
    fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩

end TriOctagon.StripCase
