module

public import TriOctagon.PhaseScaleWindow

/-! A common seed and parameter disk on compact bands, uniform over every initial direction. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open Metric
open scoped NNReal
variable {z : ℂ}

def Disk (g ε r : ℝ) (s : Set (Frame × ℂ)) := ∀ ψ : ℝ, ∀ ζ : ℂ, (frame ψ,ζ) ∈ s →
  ∃ T : Tube g ε ψ, T.Covers (closedBall 0 r) (ball ζ r)

theorem local_disk (hr : Range (1-3*g) ε) (hn : b g (origin φ z) ≠ 0)
    (hs0 : ‖b g (origin φ z)‖ < 1) :
    ∃ U ∈ 𝓝 (frame φ,z), ∃ ρ : ℝ, 0 < ρ ∧ Disk g ε ρ U := by
  obtain ⟨s,hs,h1,hs'⟩ := stable hr φ hs0
  obtain ⟨a,t,ht,ha⟩ := (smooth (ε:=ε) hn).exists_lipschitzOnWith
  obtain ⟨b',v,hv,hb⟩ := (obs_smooth φ z).1.exists_lipschitzOnWith
  have hd : Tendsto Prod.fst (𝓝 (atFrame φ (origin φ z))) (𝓝 (origin φ z)) :=
    continuous_fst.tendsto _
  obtain ⟨r,hp,H⟩ := Metric.mem_nhds_iff.mp (((near ε hn).and (hd.eventually hs')).and
    ((hd.eventually (show ∀ᶠ p in 𝓝 (origin φ z), p ∈ t from ht)).and hv))
  let k := (a:ℝ)+1+b'
  let A := k/(1-s)
  let gap (u : Frame × ℂ × ℂ) :=
    dist (((0,u.2.1),(u.1.1,u.2.2)) : P) (origin φ z) + A * ‖((0,u.2.1) : X)‖
  have hc : Continuous gap := by unfold gap; fun_prop
  have h0 : gap (frame φ,0,z) < r := by
    change dist (origin φ z) (origin φ z) + A * ‖(0:X)‖ < r
    simpa using hp
  obtain ⟨δ,hδ,hl⟩ := Metric.mem_nhds_iff.mp
    ((hc.tendsto (frame φ,0,z)).eventually (gt_mem_nhds h0))
  let ρ := δ/2
  have hρ := half_pos hδ
  refine ⟨ball (frame φ,z) (min r ρ),ball_mem_nhds _ (lt_min hp hρ),ρ,hρ,?_⟩
  intro ψ ζ he
  rw [mem_ball,Prod.dist_eq,max_lt_iff,lt_min_iff,lt_min_iff] at he
  have hf (p : P) (h : p ∈ ball (origin φ z) r) :
      atFrame ψ p ∈ ball (atFrame φ (origin φ z)) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt h he.1.1
  have valid (p : P) (h : p ∈ ball (origin φ z) r) :
      Good g ε ψ p := (H (hf p h)).1.1 ψ rfl
  refine ⟨⟨φ,z,r,hp,s,hs,h1,k,by unfold k; positivity,valid,fun p h => (H (hf p h)).1.2,?_,?_⟩,?_⟩
  · intro p h
    have hz : zeroed p ∈ ball (origin φ z) r := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff] at h ⊢
      exact ⟨by simpa [zeroed,origin] using hp,h.2⟩
    have he := ha.dist_le_mul _ (H (hf p h)).2.1 _ (H (hf _ hz)).2.1
    have hu : dist p (zeroed p) = ‖p.1‖ := by
      rw [Prod.dist_eq]; simp [zeroed]
    simp only [atFrame] at he
    rw [at_zeroed ε (valid _ h).2.2.1,hu] at he
    refine (dist_triangle_right _ _ (zeroed p)).trans ?_
    rw [hu,show k = (a:ℝ)+1+b' from rfl,add_mul,add_mul,one_mul]
    exact (add_le_add he le_rfl).trans (le_add_of_nonneg_right (by positivity))
  · intro p h u j
    have hu := hb.dist_le_mul _ (H (hf p h)).2.2 _ (H (hf u j)).2.2
    have e : dist (atFrame ψ p) (atFrame ψ u) = dist p u := by
      rw [Prod.dist_eq]; simp [atFrame]
    rw [e] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) dist_nonneg)
  · intro w hw x hx
    apply hl (a:=(frame ψ,x,w))
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq]
    have h := half_lt_self hδ
    exact max_lt (he.1.2.trans h) (max_lt (lt_of_le_of_lt hx h)
      ((dist_triangle _ ζ _).trans_lt (by rw [mem_ball] at hw; unfold ρ at *; linarith [he.2.2])))


theorem Disk.restrict {r ρ : ℝ} {S : Set (Frame × ℂ)} (h : Disk g ε r S)
    (hρ : ρ ≤ r) : Disk g ε ρ S := by
  intro ψ ζ hs
  obtain ⟨T,ht⟩ := h ψ ζ hs
  exact ⟨T,fun w hw x hx => ht w (ball_subset_ball hρ hw) x (closedBall_subset_closedBall hρ hx)⟩

def StableBand (g : ℝ) (K : Set ℝ) :=
  ∀ z ∈ K, 0 < (1-3*g)*(1-9*z) ∧ (1-3*g)*(1-9*z) < 1

theorem uniform_disk (hr : Range (1-3*g) ε) {K : Set ℝ} (hk : IsCompact K)
    (hK : StableBand g K) :
    ∃ r : ℝ, 0 < r ∧ ∀ (φ : ℝ) (z : ℝ), z ∈ K →
    ∃ T : Tube g ε φ, T.Covers (closedBall 0 r) (ball (z:ℂ) r) := by
  have hu := frame_compact.prod (hk.image Complex.continuous_ofReal)
  have he : ∃ r : ℝ, 0 < r ∧ Disk g ε r (Set.range frame ×ˢ (Complex.ofReal '' K)) := by
    apply hu.induction_on (p:=fun S => ∃ r : ℝ, 0 < r ∧ Disk g ε r S)
    · exact ⟨1,by norm_num,fun _ _ h => False.elim h⟩
    · rintro S T h ⟨r,hp,hT⟩
      exact ⟨r,hp,fun ψ w hw => hT ψ w (h hw)⟩
    · rintro S T ⟨r,hp,hS⟩ ⟨s,hq,hT⟩
      refine ⟨min r s,lt_min hp hq,?_⟩
      intro ψ w hw
      rcases hw with ha|ha
      · exact hS.restrict (min_le_left _ _) ψ w ha
      · exact hT.restrict (min_le_right _ _) ψ w ha
    · rintro ⟨u,w⟩ ⟨⟨ψ,rfl⟩,z,hz,rfl⟩
      obtain ⟨hp,hs⟩ := hK z hz
      have e : b g (origin ψ z) = (((1-3*g)*(1-9*z):ℝ):ℂ) := by simp [b,origin]
      have hn : b g (origin ψ z) ≠ 0 := e.trans_ne (Complex.ofReal_ne_zero.mpr hp.ne')
      obtain ⟨U,hU,h⟩ := local_disk hr hn
        (by rwa [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp])
      exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  obtain ⟨r,hp,h⟩ := he
  exact ⟨r,hp,fun ψ z hz => h ψ z ⟨⟨ψ,rfl⟩,z,hz,rfl⟩⟩

theorem base_disk (hr : Range (1-3*g) ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : ℝ, ∃ T : Tube g ε φ,
      T.Covers (closedBall 0 r) (ball 0 r) := by
  have hb : StableBand g {0} := by
    rintro z rfl
    simpa using And.intro (hr.r0.trans hr.ra) hr.a1
  obtain ⟨r,hp,h⟩ := uniform_disk hr isCompact_singleton hb
  exact ⟨r,hp,fun ψ => by simpa using h ψ 0 rfl⟩

end TriOctagon.PhaseScale
