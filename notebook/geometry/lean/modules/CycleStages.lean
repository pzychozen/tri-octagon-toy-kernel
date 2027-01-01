import CycleKick

/-! Piecewise reconstruction of each update from actual prestages, followed by
the simultaneous partial kick. Between-tick motion is an analysis convention. -/
noncomputable section
namespace TriOctagon.CycleStages
open StripGraph Alternating
open Strip (V reflect)
open StripNewton (Parameters domain)
open Readouts (Triad mirror)
open Symmetry (rotate)
open CycleBoxes CycleSign CycleChord CycleKick
open Native (sync pre)

def before (p : Model) (x : Triad) := pre p.ε p.g p.k x
def partialModel (p : Model) (s : ℝ) : Model := {p with l := s*p.l}
def leg (p : Model) (x : Triad) (t : ℝ) : Triad :=
  if t ≤ 1/2 then line x (before p x) (2*t)
  else F (partialModel p (2*t-1)) x
def route (p : Model) (x : Triad) (t : ℝ) : Triad :=
  if t ≤ 1 then leg p x t else leg p (F p x) (t-1)

theorem endpoints (p : Model) (x : Triad) :
    leg p x 0 = x ∧ leg p x (1/2) = before p x ∧ leg p x 1 = F p x := by
  refine ⟨?_,?_,?_⟩
  · funext i; norm_num [leg,line]
  · funext i; norm_num [leg,line]
  · norm_num [leg,partialModel]

theorem continuous_leg (p : Model) (x : Triad) : Continuous (leg p x) := by
  unfold leg
  refine continuous_if_le continuous_id continuous_const
    (((line_cont _ _).comp (show Continuous fun t : ℝ => 2*t by fun_prop)).continuousOn)
    ?_ ?_
  · apply Continuous.continuousOn
    change Continuous (fun t : ℝ => sync ((2*t-1)*p.l) (before p x))
    apply continuous_pi
    intro i
    unfold sync Native.turn Native.kick
    fun_prop
  · intro t h
    change t = 1/2 at h
    subst t
    funext i
    norm_num [line,before,F,partialModel,Native.step,sync,Native.turn,Native.kick]

theorem continuous_route (p : Model) (x : Triad) : Continuous (route p x) := by
  unfold route
  refine continuous_if_le continuous_id continuous_const
    (continuous_leg _ _).continuousOn
    (((continuous_leg _ _).comp (show Continuous fun t : ℝ => t-1 by fun_prop)).continuousOn) ?_
  intro t h
  change t = 1 at h
  subst t
  rw [sub_self,(endpoints _ _).2.2,(endpoints _ _).1]

theorem route_ends (p : Model) (x : Triad) :
    route p x 0 = x ∧ route p x 1 = F p x ∧ route p x 2 = F p (F p x) := by
  norm_num [route,(endpoints p x).1,(endpoints p x).2.2,(endpoints p (F p x)).2.2]

theorem leg_rotate {p : Model} {x : Triad} {b : ℂ} (hx : regular p x)
    (hb : ‖b‖ = 1) (t : ℝ) : leg p (rotate b x) t = rotate b (leg p x t) := by
  unfold leg
  split
  · rw [before,Symmetry.pre_rotate _ _ _ _ hb,line_rotate]
    rfl
  · exact F_rotate (p:=partialModel p (2*t-1)) hx hb

theorem leg_mirror (p : Model) (x : Triad) (t : ℝ) :
    leg p (mirror x) t = mirror (leg p x t) := by
  unfold leg
  split
  · rw [before,pre_mirror]
    funext i
    simp [before,line,mirror,map_ofNat]
  · exact F_mirror _ _

variable {p : Model} {z : V}

theorem first_leg (hp : Parameters p) (hz : z ∈ domain)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Narrow (leg p (input p z) t) := by
  unfold leg
  split
  · exact clear_narrow (line_clear (initial hp hz) (prestage hp hz).1
      ⟨by linarith [ht.1],by linarith⟩)
  · exact narrow_turn hp hz (s:=2*t-1) ⟨by linarith,by linarith [ht.2]⟩

theorem second_leg (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Narrow (leg p (F p (input p z)) t) := by
  have h := StripCase.cycle hp hz he
  have reg : regular p (mirror (input p z)) := by
    intro i
    rw [pre_mirror]
    simpa [mirror] using h.live i
  rw [h.lift,leg_rotate reg (phase_unit h.chart),leg_mirror]
  exact rotated (mirrored (first_leg hp hz ht)) (phase_unit h.chart)

theorem staged (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) {b : ℂ} (hb : ‖b‖ = 1) :
    NoSwap (route p (rotate b (input p z))) := by
  have h := StripCase.cycle hp hz he
  apply no_swap _ (continuous_route _ _).continuousOn
  · rw [(route_ends _ _).2.2,(route_ends _ _).1,(h.neutral hb).1]
  intro t ht
  unfold route
  split
  · rename_i hle
    rw [leg_rotate h.live hb]
    exact rotated (first_leg hp hz ⟨ht.1,hle⟩) hb
  · rw [F_rotate h.live hb,leg_rotate h.other_regular hb]
    exact rotated (second_leg hp hz he ⟨by linarith,by linarith [ht.2]⟩) hb

def Both (p : Model) (x : Triad) : Prop :=
  F p (F p x) = x ∧ F p x ≠ x ∧
  NoSwap (chord x (F p x)) ∧ NoSwap (route p x)

theorem both (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) {b : ℂ} (hb : ‖b‖ = 1) :
    Both p (rotate b (input p z)) := by
  obtain ⟨_,a,c,d⟩ := (CycleChord.selected hp hz he).2.2.2.2 b hb
  exact ⟨a,c,d,staged hp hz he hb⟩

theorem family :
    ∃ u : BranchChart.U, FlipArithmetic.Host u ∧ FlipJet.Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧
        ∀ t ∈ Endpoint.band u, Endpoint.Root u t (y t) ∧
          ∀ b : ℂ, ‖b‖ = 1 →
            Both (ABC.model u t) (rotate b (input (ABC.model u t) (y t))) := by
  obtain ⟨u,hu,fx,g,y,hg,he,_,_,_,ht⟩ := Endpoint.continuation
  refine ⟨u,hu,fx,g,y,hg,he,?_⟩
  intro t h
  have r := (ht t h).1
  exact ⟨r,fun _ hb => both (Endpoint.params hu fx h) r.1 r.2 hb⟩

#print axioms family
end TriOctagon.CycleStages
