import VesicaMiss
import VesicaPair

/-! Strict first entry in the original U+ box, counting the launch at zero.
The interval formula for the last coordinate follows CriticalProjection. -/

noncomputable section
namespace TriOctagon.VesicaFirst
open Flight VesicaMiss
open Alternating (Tri Model anchor gauge F paper)
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open CriticalProjection (Site host col dot checked dot_bound)
open StripEndpoint (U Up scaleM3)
open scoped ComplexConjugate
open VesicaPair (Recognized Shared)
open VesicaFlight (launch)
open ABC (model)
open Endpoint (stop)

set_option exponentiation.threshold 310
set_option maxHeartbeats 1200000

variable {a : Row} {p : Model} {x : Tri}

theorem last_bound (hx : Host p.u) (fx : Mu p.u p.u = p.u)
    (hc : Covers a x) (hr : 0 ≤ (normSq a).lo) (hn : 0 < (den a).lo) :
    anchor p x ≠ 0 ∧ In (last a) (BranchChart.proj p.u (gauge p x) 4) := by
  have hosted (i : Site) : In (host i) (p.u i) :=
    checked hx fx (e:=.coord i) rfl
  have basis (i : Site) : In (col true i) (BranchChart.basis p.u true i) := by
    rw [← FlipJet.basis_real]
    exact checked hx fx (CriticalProjection.admissible.1 true i)
  have entry (i : Site) : Contains (sample a i) (x i) := by
    have sites : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases sites i with rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  have hre : In (ar a) (anchor p x).re := by
    have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
    simp only [anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
      Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton]
    simp [← add_assoc]
    exact dot_bound (y:=fun i => (x i).re) (b:=rx a) hosted (fun i => (entry i).1)
  have him : In (ai a) (anchor p x).im := by
    rw [BranchChart.on_plane]
    exact dot_bound (y:=fun i => (x i).im) (b:=ix a) hosted (fun i => (entry i).2)
  have hnrm : In (den a) ‖anchor p x‖ := by
    simp only [Complex.norm_def,Complex.normSq_apply]
    exact radical ((hre.mul hre).add (him.mul him)) hr
  have im (i : Site) : In (imag a i) (gauge p x i).im := by
    have he : (gauge p x i).im = ((x i).im*(anchor p x).re -
        (x i).re*(anchor p x).im) * ‖anchor p x‖⁻¹ := by
      change (conj (anchor p x / (‖anchor p x‖ : ℂ)) * x i).im = _
      simp [div_eq_mul_inv,← Complex.ofReal_inv]
      ring
    rw [he]
    exact (((entry i).2.mul hre).sub ((entry i).1.mul him)).mul (reciprocal hnrm hn)
  have hp := lt_of_lt_of_le (by exact_mod_cast hn : (0:ℝ) < (den a).lo) hnrm.1
  exact ⟨norm_ne_zero_iff.mp (pos_of_mul_pos_left hp positive.le).ne',
    dot_bound (y:=fun i => (gauge p x i).im) basis im⟩

def Misses (p : Model) (x : Tri) : Prop :=
  anchor p x ≠ 0 ∧ ¬ Up (BranchChart.proj p.u (gauge p x))

theorem rejected (hx : Host p.u) (fx : Mu p.u p.u = p.u)
    (hc : Covers a x) (hout : outside a = true) : Misses p x := by
  rw [outside,decide_eq_true_eq] at hout
  obtain ⟨hn,hl,hu⟩ := last_bound (p:=p) hx fx hc hout.1 hout.2.1
  refine ⟨hn,?_⟩
  intro h
  have h₄ := h 4
  have he : scaleM3 = ((2^306:ℤ):ℝ) := by norm_num [scaleM3]
  have hp : (0:ℝ) < ((2^306:ℤ):ℝ) := by positivity
  rw [he] at h₄
  rcases hout.2.2 with hb|hb
  · apply (not_le.mpr h₄.1)
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast hb : ((last a).hi:ℝ) * ((2^306:ℤ):ℝ) ≤ ((U 4).1:ℝ) * S)
  · apply (not_le.mpr h₄.2)
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm (BranchChart.proj p.u (gauge p x) 4)]
    exact le_trans (by exact_mod_cast hb : ((U 4).2:ℝ) * S ≤ ((last a).lo:ℝ) * ((2^306:ℤ):ℝ))
      (mul_le_mul_of_nonneg_right hl hp.le)

variable {u : BranchChart.U} {m μ : ℝ}

theorem earlier (hu : Host u) (fx : Mu u u = u) (hl : In lambda (paper u m μ).l)
    (n : ℕ) (hc : Covers a x) (he : excluded n a = true) :
    ∀ k < n, Misses (paper u m μ) ((F (paper u m μ))^[k] x) := by
  induction n generalizing a x with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [excluded,Bool.and_eq_true,decide_eq_true_eq] at he
    intro k hk
    cases k with
    | zero => exact rejected (p:=paper u m μ) hu fx hc he.1.1
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact ih (one hc hl he.1.2) he.2 k (by omega)

def First (p : Model) (n : ℕ) (x : Tri) : Prop :=
  Recognized p n x ∧ ∀ k < n, Misses p ((F p)^[k] x)

theorem first (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ) :
    First (model u μ) 197 Magnetic.input ∧ First (model u μ) 198 launch := by
  have hl := Arrival.allowance hu fx h
  obtain ⟨hc,ho⟩ := VesicaPair.visits hu fx h
  exact ⟨⟨hc,earlier (m:=val u m₁) (μ:=μ) hu fx hl 197 Flight.fourier fourier_history⟩,
    ho,earlier (m:=val u m₁) (μ:=μ) hu fx hl 198 VesicaFlight.starts midpoint_history⟩

theorem certified :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      ∃ (g y : ℝ → Strip.V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧ 0 < Arrival.δ ∧
        ∀ t, |t-stop| ≤ Arrival.δ →
          Endpoint.Persists u y t ∧ Shared (model u t) (y t) ∧
          First (model u t) 197 Magnetic.input ∧ First (model u t) 198 launch := by
  obtain ⟨u,hu,fx,g,y,hg,he,hd,ht⟩ := VesicaPair.neighborhood
  exact ⟨u,hu,fx,g,y,hg,he,hd,fun t h =>
    ⟨(ht t h).1,(ht t h).2,first hu fx h⟩⟩

#print axioms TriOctagon.VesicaFirst.certified

end TriOctagon.VesicaFirst
