module

public import TriOctagon.D1Uniform

/-! The local correspondence and cubic rate for the selected native
branches with no coefficient or implicit-function assumptions. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology Asymptotics

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h : ℝ}

theorem sigma_swap (c : Site) (x : Vec) : sigma (swap c x) = sigma x := by
  let e : Equiv.Perm Site := ⟨fun i => c-i,fun i => c-i,sub_sub_cancel c,sub_sub_cancel c⟩
  exact Equiv.sum_comp e x

theorem profile_swap (hf : Family δ ρ r y) {x : Vec} (hx : ‖x‖ < δ) (c : Site) :
    r (swap c x) = swap c (r x) := by
  refine aligned_unique (hf.aligned _ ((swap_norm c x).trans_lt hx)).1 ?_
  intro i
  rw [sigma_swap]
  exact (hf.aligned _ hx).1 (c-i)

theorem response_swap (c : Site) (h : ℝ) (x : Vec) : SC h (swap c x) = SC h x := by
  have hi : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  have he (i j : Site) : pair (swap c x) i j = pair x (c-i) (c-j) := by
    rw [pair,sigma_swap]; rfl
  have hp (i j : Site) : pair x i j = pair x j i := by unfold pair; ring
  have hQ : Q (swap c x) = Q x := by
    simp only [Q,he]
    rcases hi with rfl|rfl|rfl
    · change pair x 0 2 * pair x 0 1 * pair x 2 1 = _
      rw [hp 2 1]; ring
    · change pair x 1 0 * pair x 1 2 * pair x 0 2 = _
      rw [hp 1 0]; ring
    · change pair x 2 1 * pair x 2 0 * pair x 1 0 = _
      rw [hp 2 1,hp 2 0,hp 1 0]; ring
  have hs : s₃ (swap c x) = s₃ x := by
    rw [s₃,s₃]
    rcases hi with rfl|rfl|rfl
    · change x 0*x 2*x 1 = _; ring
    · change x 1*x 0*x 2 = _; ring
    · change x 2*x 1*x 0 = _; ring
  have hk : Kh h (swap c x) = Kh h x := by
    simp only [Kh,sigma_swap,hs]
    have hm : swap c x 0*swap c x 1+swap c x 0*swap c x 2+swap c x 1*swap c x 2 =
        x 0*x 1+x 0*x 2+x 1*x 2 := by
      rcases hi with rfl|rfl|rfl
      · change x 0*x 2+x 0*x 1+x 2*x 1 = _; ring
      · change x 1*x 0+x 1*x 2+x 0*x 2 = _; ring
      · change x 2*x 1+x 2*x 0+x 1*x 0 = _; ring
    rw [hm]
  simp only [SC,scale,hQ,hk,hs]

theorem rate_expansion (hf : Family δ ρ r y) (hh : h ∈ rangeH) {x : Vec}
    (hx : centered x) :
    (fun t => rate y h (t • x) - cD h*A x*t^3) =O[𝓝 0] (fun t : ℝ => t^5) :=
  all_directions hf hh (actual_limit hf hh) hx

theorem leading_ratio (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ratio (onPlane r) (onPlaneRate y) (0,h) = cD h / aC h := by
  change dividedRate y (h,0) / SC h (r 0) = _
  rw [coefficient hf hh (actual_limit hf hh),hf.base,leading_response]

theorem local_correspondence :
    ∃ δ ρ r y, Family δ ρ r y ∧ ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧
      ∀ x : P, ‖x‖ < d → ∀ h ∈ rangeH,
      let c := normalized h (r x)
      let ν := rate y h x
      let t := ratio (onPlane r) (onPlaneRate y)
      let z := state (y (h,x))
      F h x (radial (r x)) = radial (r x) ∧
      relative h x z (h*ν) ∧ relative h x (ResponseDrift.flip z) (h*(-ν)) ∧
      AnalyticAt ℝ (response (onPlane r)) (x,h) ∧ AnalyticAt ℝ (onPlaneRate y) (x,h) ∧
      AnalyticAt ℝ t (x,h) ∧ 0 < response (onPlane r) (x,h) ∧ 0 < onPlaneRate y (x,h) ∧
      0 < t (x,h) ∧ (c = 0 ↔ x.val 0 = x.val 1 ∨ x.val 1 = x.val 2 ∨ x.val 2 = x.val 0) ∧
      (ν = 0 ↔ c = 0) ∧ (0 < c ↔ 0 < ν) ∧ (c < 0 ↔ ν < 0) ∧ ν = t (x,h)*c ∧
      c = A x*SC h (r x) ∧ ν = A x*dividedRate y (h,x) ∧
      (∀ i, SC h (r (swap i x)) = SC h (r x) ∧
        dividedRate y (h,swap i x) = dividedRate y (h,x)) := by
  obtain ⟨δ,ρ,r,y,hf⟩ := matched
  obtain ⟨s,hs,hδ,hu⟩ := sign_comparison hf (positive_quotient hf (fun _ hh => actual_limit hf hh))
  obtain ⟨d,hd,hv⟩ := uniform_division hf
  refine ⟨δ,ρ,r,y,hf,min s d,lt_min hs hd,(min_le_left _ _).trans hδ,?_⟩
  intro x hx h hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  have ha : ‖x.val‖ < δ := h₁.trans_le hδ
  obtain ⟨hF,hG,hH,_⟩ := witnesses hf hh ha
  obtain ⟨_,he,hc⟩ := hv _ h₂ h hh
  obtain ⟨hI,hJ,hK,hL,hM,hN,hO,hP,hQ,hR,hS⟩ := hu x h₁ h hh
  refine ⟨hF,hG,hH,hI,hJ,hK,hL,hM,hN,hO,hP,hQ,hR,hS,
    response_factor (hf.aligned _ ha).1 h,he,fun i => ⟨?_,hc i⟩⟩
  rw [profile_swap hf ha,response_swap]

end TriOctagon.D1
