module

public import TriOctagon.ABCTangent
public import TriOctagon.ABCPhaseLift
public import TriOctagon.ABCPrefactor

/-! G-02. Contraction of the original quotient in a moving norm and
one common limiting rotation for the two native subsequences. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology FlipArithmetic Alternating Symmetry Readouts
open Strip (V)
variable {u : U} {s : ℝ → V} {b : ℝ → ℝ}

def Attracting (p : Model) (y : Tri) :=
  ∀ᶠ x in 𝓝 y, ∃ c : ℂ, ‖c‖ = 1 ∧
    Tendsto (fun n : ℕ => (F p ∘ F p)^[n] x) atTop (𝓝 (rotate c y)) ∧
    Tendsto (fun n : ℕ => F p ((F p ∘ F p)^[n] x)) atTop (𝓝 (rotate c (F p y)))

theorem Germ.tangent_contraction (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), size (readLine u) (deriv (stateAt u s) a)
      (jac u (track u s a) (deriv (stateAt u s) a)) < 1 := by
  exact tangent_strict (A:=fun a => jac u (track u s a)) (read_tangent hu) (gains hu).1
    (hs.velocity.mono_left nhdsWithin_le_nhds) (hs.response_limit hu fx)
    (hs.scale_zero.mono_left nhdsWithin_le_nhds) ((hs.scale_positive hu).and
      (((hs.normal_tangent hu).filter_mono nhdsWithin_le_nhds).and (hs.tangent_identity hu fx)))

theorem Germ.transverse_contraction (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ v, readLine u v = 0 →
      size (readLine u) (deriv (stateAt u s) a) (jac u (track u s a) v) ≤ 19/20*‖v‖ := by
  exact transverse_strict (P:=readLine u)
    (stable_origin hu fx ((extended_smooth hu fx _).of_le (by simp)))
    (hs.velocity.mono_left nhdsWithin_le_nhds)
    ((hs.jac_limit hu fx).mono_left nhdsWithin_le_nhds)

theorem at_model {p : Model} {y e : V} {P : V →L[ℝ] ℝ} {D : V →L[ℝ] V}
    (hu : 0 < p.u 0) (hc : Exchanged p (BranchChart.slice p.u y))
    (he : P e = 1) (hd : HasFDerivAt (Strip.reflect ∘ BranchChart.q p) D y)
    (hl : size P e (D e) < 1)
    (hv : ∀ v, P v = 0 → size P e (D v) ≤ 19/20 * ‖v‖) :
    Attracting p (BranchChart.slice p.u y) :=
  phase_lift hu hc he hd hl (by norm_num : (0:ℝ) ≤ 19/20) (by norm_num) hv

theorem at_parameter {μ : ℝ} {y e : V} {D : V →L[ℝ] V}
    (hu : Host u) (hc : Exchanged (model u μ) (BranchChart.slice u y))
    (he : readLine u e = 1) (hd : HasFDerivAt (H u μ) D y)
    (hl : size (readLine u) e (D e) < 1)
    (hv : ∀ v, readLine u v = 0 → size (readLine u) e (D v) ≤ 19/20 * ‖v‖) :
    Attracting (model u μ) (BranchChart.slice u y) :=
  at_model (p:=model u μ) (y:=y) (FlipJet.pos hu 0) hc he hd hl hv

theorem tracked_derivative {μ : ℝ} {z : V} {p : ℝ × V}
    (hd : DifferentiableAt ℝ (jointH u) p) (hμ : p.1 = μ) (hz : p.2 = z) :
    HasFDerivAt (H u μ) (jac u p) z := by
  subst μ z
  exact jac_has hd

theorem along_point {a : ℝ} (hu : Host u)
    (he : Exchanged (model u (load s a)) (BranchChart.slice u (stateAt u s a)))
    (hv : readLine u (deriv (stateAt u s) a) = 1)
    (hd : DifferentiableAt ℝ (jointH u) (track u s a))
    (hc : size (readLine u) (deriv (stateAt u s) a)
      (jac u (track u s a) (deriv (stateAt u s) a)) < 1)
    (ht : ∀ v, readLine u v = 0 →
      size (readLine u) (deriv (stateAt u s) a) (jac u (track u s a) v) ≤ 19/20*‖v‖) :
    Attracting (model u (load s a)) (channel u s a) :=
  at_parameter (μ:=load s a) (y:=stateAt u s a) (e:=deriv (stateAt u s) a)
    (D:=jac u (track u s a)) hu he hv (tracked_derivative (μ:=load s a) (z:=stateAt u s a) hd rfl rfl) hc ht

theorem Germ.native_attraction (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Attracting (model u (load s a)) (channel u s a) := by
  filter_upwards [hs.exchanged hu fx,(hs.normal_tangent hu).filter_mono nhdsWithin_le_nhds,
    (hs.joint_live hu fx).filter_mono nhdsWithin_le_nhds,hs.tangent_contraction hu fx,
    hs.transverse_contraction hu fx] with a he hv hd hc ht
  exact along_point (s:=s) (a:=a) hu he hv hd hc ht

def Alternates (p : Model) (y : Tri) := Exchanged p y ∧ F p (F p y) = y ∧ F p y ≠ y ∧
  Attracting p y ∧ 0 < wx y ∧ 0 < wy y ∧ gamma y < 0 ∧ wx (F p y) = -wx y ∧
    wy (F p y) = -wy y ∧ gamma (F p y) = -gamma y

theorem Germ.alternates (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hb : PositiveLift s b) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), Alternates (model u μ) (channel u s (b μ)) := by
  filter_upwards [hb.tends.eventually (hs.native_attraction hu fx),
    hb.tends.eventually (hs.exchanged hu fx),hb.right,hs.axial_cycle hu fx hb] with μ ha he hr hw
  rw [hr] at ha he
  exact ⟨he,he.primitive.1,he.primitive.2,ha,hw⟩

theorem supercritical :
    ∃! u : U, Host u ∧ FlipJet.Mu u u = u ∧
      (0.0865248497217 < val u FlipJet.c ∧ val u FlipJet.c < 0.0865248497219) ∧
      (25.000075367 < prefactor u ∧ prefactor u < 25.000075368) ∧
      ∃ (s : ℝ → V) (b : ℝ → ℝ), Germ u s ∧ PositiveLift s b ∧
        (∀ᶠ μ in 𝓝[>] (0:ℝ), Alternates (model u μ) (channel u s (b μ))) ∧
        Tendsto (fun μ => b μ ^ 2 / μ) (𝓝[>] 0) (𝓝 (slope u / val u FlipJet.c)) ∧
        Tendsto (fun μ => Real.sqrt (axialSq (channel u s (b μ))) / Real.sqrt μ)
          (𝓝[>] 0) (𝓝 (prefactor u)) := by
  obtain ⟨u,⟨hu,h⟩,huniq⟩ := FlipJet.unique_host
  have fx := (FlipJet.host_model u).trans h
  obtain ⟨s,hs⟩ := start hu fx
  obtain ⟨b,hb⟩ := hs.lift hu
  refine ⟨u,⟨hu,fx,(FlipJet.coefficient_real hu).2.2,prefactor_bound hu,s,b,hs,hb,
    hs.alternates hu fx hb,hs.amplitude hu hb,hs.scale_axial hu hb⟩,?_⟩
  rintro v ⟨hv,fv,_⟩
  exact huniq v ⟨hv,(FlipJet.host_model v).symm.trans fv⟩

end TriOctagon.ABC
