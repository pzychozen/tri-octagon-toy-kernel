module

public import TriOctagon.EntranceSlope

/-! From the saved index-300 quotient box, certify the genuine next update
and carry its phase-corrected orbit to a single limiting rotation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EntranceBox
open Strip StripGraph StripNewton StripCase StripEndpoint Alternating Metric Symmetry
open Filter Topology
open scoped ComplexConjugate

variable {p : Model} {z x : V} {y : Tri} {r : ℝ}

theorem decode_q (hp : Parameters p) (v : V) :
    quotient p (input p v) = input p (BranchChart.q p v) := by
  simpa only [StripLift.decode,StripLift.read,basis.apply_symm_apply,input,BranchChart.q,
    quotient] using (StripLift.decode_read (host_pos hp 0) (F p (input p v))).symm

theorem mirrored (p : Model) (v : V) : input p (reflect v) = Readouts.mirror (input p v) := by
  funext i
  apply Complex.ext <;> norm_num [input,BranchChart.slice,BranchChart.reflect_coord,Readouts.mirror]
  ring

def safe (p : Model) (v : V) : Prop :=
  regular p (input p v) ∧ anc p v ≠ 0

theorem safe_domain (hp : Parameters p) (hx : x ∈ domain) : safe p x :=
  ⟨(hp.fullInput hx).live,denom_ne hp hx⟩

theorem safe.turn (h : safe p x) : safe p (reflect x) := by
  constructor
  · intro i
    rw [mirrored,Alternating.pre_mirror]
    simpa [Readouts.mirror] using h.1 i
  · change anchor p (F p (input p (reflect x))) ≠ 0
    rw [mirrored,F_mirror,anchor_mirror]
    simpa [anc,turned] using h.2

def AtPoint (p : Model) (y : Tri) (v : V) := anchor p y ≠ 0 ∧ gauge p y = input p v

theorem AtPoint.advance (h : AtPoint p y x) (hp : Parameters p) (hs : safe p x) :
    AtPoint p (F p y) (BranchChart.q p x) := by
  have hn := phase_unit h.1
  have hm := unframe h.1
  rw [h.2] at hm
  have ht : F p y = rotate (phase p y) (F p (input p x)) := by
    exact (congrArg (F p) hm.symm).trans (F_rotate hs.1 hn)
  rw [AtPoint,ht,anchor_rotate,gauge_rotate hn]
  refine ⟨mul_ne_zero (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) hs.2,decode_q hp x⟩

theorem AtPoint.start (hp : Parameters p) (a : anchor p y ≠ 0)
    (b : X300 (BranchChart.proj p.u (gauge p y))) :
    ∃ v, AtPoint p y v ∧ X300 v := by
  refine ⟨_,⟨a,?_⟩,b⟩
  simpa only [StripLift.decode,StripLift.read,basis.apply_symm_apply] using
    (StripLift.decode_read (host_pos hp 0) y).symm

theorem entry (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (a : anchor p y ≠ 0) (b : X300 (BranchChart.proj p.u (gauge p y))) :
    ∃ v, AtPoint p (F p y) v ∧ Up v ∧ Near z v radius := by
  obtain ⟨w,hw,hs⟩ := AtPoint.start hp a b
  have hl := (safe_domain hp ((start ht hs).mem ht)).turn
  rw [involution] at hl
  obtain ⟨hh,hu⟩ := last_update hp ht hz he hs
  exact ⟨_,hw.advance hp hl,hu,hh.mono (mul_le_of_le_one_left rad_pos.le rate_bound.2.le)⟩

theorem advance_two (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (a : AtPoint p y x) (b : Near z x r) (hr : 0 ≤ r) (hs : r ≤ radius) :
    ∃ v, AtPoint p (F p (F p y)) v ∧ Near z v (rate^2*r) := by
  have h₁ := shrink hp ht hz he b hr hs
  have h₂ := (mul_le_of_le_one_left hr rate_bound.2.le).trans hs
  have h₃ := shrink hp ht hz he h₁ (mul_nonneg rate_bound.1.le hr) h₂
  have hc := (safe_domain hp ((h₁.mono h₂).mem ht)).turn
  rw [step,involution] at hc
  rw [step,step,BranchChart.equivariant,involution,← mul_assoc,← sq] at h₃
  exact ⟨_,(a.advance hp (safe_domain hp ((b.mono hs).mem ht))).advance hp hc,h₃⟩

theorem tail (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (s : ℕ → Tri) (hs : ∀ n, s (n+1) = F p (F p (s n)))
    (a : AtPoint p (s 0) x) (b : Near z x radius) :
    ∀ n, ∃ v, AtPoint p (s n) v ∧ Near z v ((rate^2)^n*radius) := by
  intro n
  induction n with
  | zero => simpa using (show ∃ v, AtPoint p (s 0) v ∧ Near z v radius from ⟨x,a,b⟩)
  | succ n ih =>
    obtain ⟨v,hv,hb⟩ := ih
    rw [hs,pow_succ',mul_assoc]
    have hh : rate^2 ≤ 1 := by norm_num [rate]
    exact advance_two hp ht hz he hv hb (mul_nonneg (by positivity) rad_pos.le)
      (mul_le_of_le_one_left rad_pos.le (pow_le_one₀ (sq_nonneg _) hh))

theorem enters_trap (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (s : ℕ → Tri) (hs : ∀ n, s (n+1) = F p (F p (s n)))
    (a : AtPoint p (s 0) x) (b : Near z x radius) :
    ∃ U δ K n, Trap p (input p z) U δ K (9601/10000) ∧
      anchor p (s n) ≠ 0 ∧ gauge p (s n) ∈ U := by
  obtain ⟨U,δ,K,hU,hh⟩ := StripLift.trap hp hz he
  choose v hv hb using tail hp ht hz he s hs a b
  have hvz : Tendsto v atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hρ := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg rate)
      (show rate^2 < 1 by norm_num [rate])).mul_const radius
    have h₀ := hρ.const_mul (100:ℝ)
    rw [zero_mul,mul_zero] at h₀
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hb n).dist_bound (mul_nonneg (by positivity) rad_pos.le)) h₀
  have hi : ContinuousAt (input p) z := by
    have hc := (StripLift.smooth p (basis.symm z)).continuousAt.comp basis.symm.continuousAt
    simpa only [StripLift.decode,Function.comp_def,basis.apply_symm_apply] using hc
  obtain ⟨n,hn⟩ := ((hi.tendsto.comp hvz).eventually hh).exists
  have hm := (hb n).mono (mul_le_of_le_one_left rad_pos.le
    (pow_le_one₀ (sq_nonneg _) (show rate^2 ≤ 1 by norm_num [rate])))
  refine ⟨U,δ,K,n,hU,(hv n).1,?_⟩
  rw [(hv n).2,← fixed (StripCase.positive hp (hm.mem ht))]
  exact hn

theorem capture {u : BranchChart.U} {m : ℝ} (h : Seed u m) (w : Tri)
    (a : anchor (paper u m (1/200)) ((F (paper u m (1/200)))^[300] w) ≠ 0)
    (b : X300 (BranchChart.proj u (gauge (paper u m (1/200)) ((F (paper u m (1/200)))^[300] w)))) :
    let p := paper u m (1/200)
    Up (BranchChart.proj u (gauge p ((F p)^[301] w))) ∧
    ∃ z : V, z ∈ domain ∧ BranchChart.q p z = reflect z ∧ Up z ∧ Exchanged p (input p z) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[301+2*n] w) atTop (𝓝 (rotate c (input p z))) ∧
      Tendsto (fun n : ℕ => (F p)^[302+2*n] w) atTop (𝓝 (rotate c (F p (input p z)))) := by
  let p := paper u m (1/200)
  have hp : Parameters p := h.params (by norm_num [window])
  obtain ⟨z,⟨hz,he⟩,_⟩ := hp.existsUnique
  have ht := Tight.root h hz he
  obtain ⟨v,hv,hu,hn⟩ := entry hp ht hz he a b
  have hv' : AtPoint p ((F p)^[301] w) v := by
    rw [show 301 = 300+1 by decide,Function.iterate_succ_apply']
    exact hv
  constructor
  · change Up (BranchChart.proj p.u (gauge p ((F p)^[301] w)))
    rw [hv'.2,input,BranchChart.read_slice (host_pos hp 0)]
    exact hu
  let s (n : ℕ) := (F p)^[301+2*n] w
  have hs (n : ℕ) : s (n+1) = F p (F p (s n)) := by
    unfold s
    rw [show 301+2*(n+1) = 301+2*n+1+1 by omega,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
  obtain ⟨U,δ,K,N,hU,ha,hb⟩ := enters_trap hp ht hz he s hs hv' hn
  obtain ⟨c,hc,h₁,h₂⟩ := hU.at_entry (N:=301+2*N) (w:=w) ha hb
  refine ⟨z,hz,he,endpoint_inside h hz he,hU.cycle,c,hc,(tendsto_add_atTop_iff_nat N).mp ?_,
    (tendsto_add_atTop_iff_nat N).mp ?_⟩
  · exact h₁.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] w) (show 301+2*N+2*n = 301+2*(n+N) by omega))
  · exact h₂.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] w) (show 301+2*N+1+2*n = 302+2*(n+N) by omega))

end TriOctagon.EntranceBox
