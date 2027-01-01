import Endpoint

/-!
# The same Fourier launch on both sides of the nominal endpoint

The inherited 300-update flight test admits a full dyadic cell in λ.
Rechecking at sixteen extra bits puts the nominal λ strictly inside.
The selected root and the update-301 entrance trap remain compatible
with this entire smaller range. No assertion is made about the maximal
parameter range of Fourier capture.
-/

set_option autoImplicit false
noncomputable section
namespace TriOctagon.Arrival

open Strip StripGraph StripNewton StripCase StripEndpoint
open Alternating Symmetry Filter Topology Matrix Metric
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open CriticalGrid (enclosed enclose)
open CriticalHost (scale box scale_pos bracket)
open Endpoint (stop band)
open ABC (model)

def cell : Cell := (Flight.parameter*65536 + 1,(Flight.parameter+1)*65536 - 1)
def δ : ℝ := 1/((Flight.S:ℝ)*65536)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem refinement :
    enclosed scale box CriticalSeed.endpoint (Flight.S*65536) cell := by
  decide +kernel

theorem scale_positive : 0 < Flight.S * 65536 := by decide +kernel

theorem dyadic : δ = 1 / (2:ℝ)^1424 := by
  rw [δ, Flight.S, Int.cast_pow, Int.cast_ofNat,
    show 1424 = 1408+16 by decide, pow_add]
  norm_num

theorem nontrivial : 0 < δ := by
  exact one_div_pos.mpr (mul_pos Flight.positive (by norm_num))

theorem within : δ ≤ Endpoint.radius := by
  have h : (10:ℝ)^18 ≤ Flight.S := by exact_mod_cast
    (by decide +kernel : (10:ℤ)^18 ≤ Flight.S)
  rw [δ, Endpoint.radius, div_le_div_iff₀ (mul_pos Flight.positive (by norm_num)) (by norm_num)]
  linarith only [h]

variable {u : BranchChart.U} {μ : ℝ}

theorem nominal (hu : Host u) (fx : Mu u u = u) :
    In cell ((model u stop).l * ((Flight.S*65536:ℤ):ℝ)) := by
  have hc := enclose scale_pos (bracket hu fx) scale_positive refinement
  have ht : val u (FlipArithmetic.E.rat 1 200) = 1/200 := by norm_num [val]
  rw [CriticalSeed.endpoint,FlipArithmetic.val_add,ht,FlipJet.critical,
    FlipArithmetic.val_div,FlipArithmetic.val_add,FlipArithmetic.val_one,
    FlipArithmetic.val_div,FlipArithmetic.val_one,FlipArithmetic.val_nat] at hc
  exact hc

theorem retain {s x y a : ℝ} (hs : 0 < s)
    (hx : a*65536+1 ≤ x*(s*65536) ∧ x*(s*65536) ≤ (a+1)*65536-1)
    (hy : |y-x| ≤ 1/(s*65536)) : a ≤ y*s ∧ y*s ≤ a+1 := by
  have hg := mul_pos hs (by norm_num : (0:ℝ)<65536)
  rw [le_div_iff₀ hg, ← abs_of_pos hg, ← abs_mul, abs_le] at hy
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem allowance (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ δ) :
    Flight.In Flight.lambda (model u μ).l := by
  have hc := nominal hu fx
  simp only [In,cell,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_sub,
    Int.cast_ofNat] at hc
  simp only [Flight.In,Flight.lambda,Int.cast_add,Int.cast_one]
  apply retain Flight.positive hc
  simpa only [model,paper,add_sub_add_left_eq_sub,δ] using h

set_option maxHeartbeats 400000

theorem contains : endpoint.L.lo*Flight.S ≤ Flight.lambda.lo*Boxes.S ∧
    Flight.lambda.hi*Boxes.S ≤ endpoint.L.hi*Flight.S := by decide +kernel

theorem narrow {x : ℝ} (h : Flight.In Flight.lambda x) : Boxes.In endpoint.L x := by
  constructor <;> apply (mul_le_mul_iff_left₀ Flight.positive).mp <;> rw [mul_right_comm x]
  · exact le_trans (by exact_mod_cast contains.1 :
      (endpoint.L.lo:ℝ) * Flight.S ≤ Flight.lambda.lo * (Boxes.S:ℝ))
      (mul_le_mul_of_nonneg_right h.1 Boxes.positive.le)
  · exact le_trans (mul_le_mul_of_nonneg_right h.2 Boxes.positive.le)
      (by exact_mod_cast contains.2 :
        (Flight.lambda.hi:ℝ) * Boxes.S ≤ endpoint.L.hi * (Flight.S:ℝ))

variable {p : Model} {z : V}

theorem admissible (hp : Parameters p) (hl : Flight.In Flight.lambda p.l) :
    Input endpoint p target := by
  refine ⟨hp.u,hp.k,narrow hl,hp.ε,hp.g,?_,StripEndpoint.test.1⟩
  intro i
  norm_num [Boxes.In,endpoint,target,Boxes.S]
  constructor <;> linarith

/- Generalize the StripEndpoint target estimate from stop to any
model carrying the same narrow parameter enclosure. -/
theorem enclosure (h : Input endpoint p target) :
    Held yBox Boxes.S (fun i _ => residual p target i) := by
  intro i _
  have hh := (h.row i (StripEndpoint.test.2 i).1).1
  have he : target i * Boxes.S = ((endpoint.X i).lo:ℝ) :=
    le_antisymm (h.state i).2 (h.state i).1
  simp only [In,yBox,StripNewton.residual,Pi.sub_apply,BranchChart.reflect_coord,sub_mul,he]
  split
  · simp only [Int.cast_sub,sub_le_sub_iff_right]
    exact hh
  · simp only [Int.cast_sub,Int.cast_neg,neg_mul,sub_le_sub_iff_right,neg_le_neg_iff]
    exact ⟨hh.2,hh.1⟩

theorem error (h : Input endpoint p target) :
    dist (update p target) target ≤ 2/10^6 := by
  have hh := combine (exactQ A) (enclosure h)
  rw [dist_eq_norm,update,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  change ‖((real A) *ᵥ residual p target) i‖ ≤ _
  rw [Real.norm_eq_abs]
  have hp : (0:ℝ) < ((S*Boxes.S:ℤ):ℝ) := by norm_num [S,Boxes.S]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul]
  let L := product (pt A) yBox i 0
  have hi : In L (((real A) *ᵥ residual p target) i * ((S*Boxes.S:ℤ):ℝ)) :=
    hh i 0
  have hk : (10:ℝ)^6 * (magnitude L:ℝ) ≤ 2 * ((S*Boxes.S:ℤ):ℝ) :=
    by exact_mod_cast (StripEndpoint.test.2 i).2
  refine le_trans (b := (magnitude L:ℝ)) ?_ ?_
  · rw [magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hi.1),hi.2.trans (le_max_right _ _)⟩
  · rw [abs_of_pos hp]
    linarith only [hk]

theorem tight (hp : Parameters p) (hl : Flight.In Flight.lambda p.l)
    (hz : z ∈ domain) (he : BranchChart.q p z = reflect z) : EntranceBox.Tight z := by
  have h := hp.lip hz member
  rw [(hp.fixed_iff _).mpr he] at h
  unfold EntranceBox.Tight
  linarith only [h,error (admissible hp hl),dist_triangle z (update p target) target]

open EntranceBox

def Arrives (p : Model) (w : Tri) (z : V) : Prop :=
  Up (BranchChart.proj p.u (gauge p ((F p)^[301] w))) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[301+2*n] w) atTop (𝓝 (rotate c (input p z))) ∧
      Tendsto (fun n : ℕ => (F p)^[302+2*n] w) atTop (𝓝 (rotate c (F p (input p z))))

/-- Same trap as EntranceBox.capture, phrased for any certified root. -/
theorem enter (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) (w : Tri)
    (a : anchor p ((F p)^[300] w) ≠ 0)
    (b : X300 (BranchChart.proj p.u (gauge p ((F p)^[300] w)))) :
    Arrives p w z := by
  obtain ⟨v,hv,hu,hn⟩ := entry hp ht hz he a b
  have hv' : AtPoint p ((F p)^[301] w) v := by
    rw [show 301 = 300+1 by decide,Function.iterate_succ_apply']
    exact hv
  constructor
  · rw [hv'.2,input,BranchChart.read_slice (host_pos hp 0)]
    exact hu
  let s (n : ℕ) := (F p)^[301+2*n] w
  have hs (n : ℕ) : s (n+1) = F p (F p (s n)) := by
    unfold s
    rw [show 301+2*(n+1) = 301+2*n+1+1 by omega,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
  obtain ⟨U,δ,K,N,hU,ha,hb⟩ := enters_trap hp ht hz he s hs hv' hn
  obtain ⟨c,hc,h₁,h₂⟩ := hU.at_entry (N:=301+2*N) (w:=w) ha hb
  refine ⟨c,hc,(tendsto_add_atTop_iff_nat N).mp ?_,
    (tendsto_add_atTop_iff_nat N).mp ?_⟩
  · exact h₁.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] w) (show 301+2*N+2*n = 301+2*(n+N) by omega))
  · exact h₂.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] w) (show 301+2*N+1+2*n = 302+2*(n+N) by omega))

theorem launch (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ δ)
    (hz : Endpoint.Root u μ z) : Arrives (model u μ) Magnetic.input z := by
  have hp := Endpoint.params hu fx (Endpoint.symmetric hu fx (h.trans within)).1
  have hl := allowance hu fx h
  have hd : CriticalProjection.Data (model u μ) ((F (model u μ))^[300] Magnetic.input) :=
    ⟨hu,fx,Flight.propagation (u:=u) (m:=val u m₁) (μ:=μ)
      hl 300 Flight.fourier Flight.checked⟩
  exact enter hp (tight hp hl hz.1 hz.2) hz.1 hz.2 _ hd.nonzero hd.saved

/-- Fourier capture on a two-sided interval of explicit positive
radius, along the same connected native family. -/
theorem fourier_neighborhood :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧ 0 < δ ∧
        ∀ t, |t-stop| ≤ δ →
          Endpoint.Persists u y t ∧ Arrives (model u t) Magnetic.input (y t) := by
  obtain ⟨u,hu,fx,g,y,hg,he,_,ha,hs,ht⟩ := Endpoint.continuation
  refine ⟨u,hu,fx,g,y,hg,he,nontrivial,?_⟩
  intro t h
  obtain ⟨hi,hj⟩ := Endpoint.symmetric hu fx (h.trans within)
  have hst := hs t ⟨hj.1,hj.2.le⟩
  exact ⟨⟨hst,(ht t hi).2.2.1,(ht t hi).2.2.2,Endpoint.native_analytic (ha t hj) hst⟩,
    launch hu fx h (ht t hi).1⟩

/-- On the same branch, the conjunction of convergence and the native
cycle properties is a neighborhood of the nominal parameter. -/
theorem interior_capture :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧
        ∀ᶠ t in 𝓝 stop, Endpoint.Persists u y t ∧
          Arrives (model u t) Magnetic.input (y t) := by
  obtain ⟨a,ha,fa,g,y,hg,he,hδ,h⟩ := fourier_neighborhood
  refine ⟨a,ha,fa,g,y,hg,he,?_⟩
  filter_upwards [closedBall_mem_nhds stop hδ] with t ht
  exact h t (by simpa only [mem_closedBall,Real.dist_eq] using ht)

#print axioms TriOctagon.Arrival.fourier_neighborhood
#print axioms TriOctagon.Arrival.interior_capture

end TriOctagon.Arrival
