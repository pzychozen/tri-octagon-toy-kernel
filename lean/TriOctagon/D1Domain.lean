module

public import TriOctagon.D1Aligned

/-! RD §3. A single open coefficient ball for the aligned branch and
both chiralities, with actual native witnesses and divided zero-step roots. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Native Filter Topology
open scoped ComplexConjugate Real

def state (y : Unknown) := embed (w y)
def orientation (z : Tri) := (conj (z 0)*z 1).im

theorem state_zero : state 0 = ref := by funext i; simp [state,embed]

theorem oriented : 0 < orientation (state 0) := by
  rw [state_zero]
  simp [orientation,ref,q,ζ]
  have := radius_pos
  positivity

theorem flipped (z : Tri) : orientation (ResponseDrift.flip z) = -orientation z := by
  simp [orientation,ResponseDrift.flip,Complex.mul_im]
  ring

def Admissible (p : Param) (v : Unknown) :=
  good p v ∧ 0 < orientation (state v)

theorem open_admissible (h : ℝ) :
    ∀ᶠ z in 𝓝 (((h,0):Param),(0:Unknown)), Admissible z.1 z.2 := by
  have hc : Continuous (fun z : Input => orientation (state z.2)) := by
    unfold orientation state embed w
    fun_prop
  exact (open_good h).and (continuousAt_const.eventually_lt hc.continuousAt oriented)

theorem solution :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ y : Param → Unknown, ∀ h ∈ rangeH, y (h,0) = 0 ∧
      ∀ᶠ p in 𝓝 (h,(0:Vec)), Selected residual Admissible ρ y p := by
  let K := rangeH ×ˢ ({(0:Vec)} : Set Vec)
  have hk : IsCompact K :=
    (show IsCompact rangeH from isCompact_Icc).prod isCompact_singleton
  have hg (p : Param) (hp : p ∈ K) : ∃ y, Germ residual p y := by
    rcases p with ⟨h,x⟩
    have he : x = 0 := hp.2
    rw [he]
    exact implicit_root (by linarith [show h ≤ 1/4 from hp.1.2])
  have ho (p : Param) (hp : p ∈ K) :
      ∀ᶠ z in 𝓝 (p,(0:Unknown)), Admissible z.1 z.2 := by
    rcases p with ⟨h,x⟩
    have he : x = 0 := hp.2
    rw [he]
    exact open_admissible _
  obtain ⟨ρ,hρ,y,hy⟩ := glue hk hg ho
  exact ⟨ρ,hρ,y,fun h hh => hy (h,0) ⟨hh,rfl⟩⟩

structure Family (δ ρ : ℝ) (r : Vec → Vec) (y : Param → Unknown) : Prop where
  delta : 0 < δ
  rho : 0 < ρ
  base : r 0 = 1
  aligned : ∀ x : Vec, ‖x‖ < δ → ResponseDrift.aligned x (r x) ∧ AnalyticAt ℝ r x ∧
    (centered x → ‖r x - 1 - (2/5:ℝ) • x‖ ≤ 3*‖x‖^2)
  ref : ∀ h ∈ rangeH, y (h,0) = 0
  local_solution : ∀ h ∈ rangeH, ∀ᶠ p in 𝓝 (h,(0:Vec)), Selected residual Admissible ρ y p
  selected : ∀ h ∈ rangeH, ∀ x : Vec, ‖x‖ < δ → Selected residual Admissible ρ y (h,x)

theorem matched : ∃ δ ρ r y, Family δ ρ r y := by
  obtain ⟨ρ,hρ,y,hy⟩ := solution
  obtain ⟨r,hr,_,ha⟩ := analytic_profile
  have hb : ∀ᶠ x in 𝓝 (0:Vec), ∀ h ∈ rangeH, Selected residual Admissible ρ y (h,x) := by
    apply (show IsCompact rangeH from isCompact_Icc).eventually_forall_of_forall_eventually
    intro h hh
    exact (continuous_swap.tendsto ((0:Vec),h)).eventually (hy h hh).2
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (ha.and hb)
  have hm (x : Vec) (hx : ‖x‖ < δ) := hu (show x ∈ Metric.ball 0 δ by simpa using hx)
  exact ⟨δ,ρ,r,y,hδ,hρ,hr,fun x hx => (hm x hx).1,fun h hh => (hy h hh).1,
    fun h hh => (hy h hh).2,fun h hh x hx => (hm x hx).2 h hh⟩

theorem pre_flip (h : ℝ) (x : Vec) (z : Tri) :
    pre h (h/6) (1+x) (ResponseDrift.flip z) = ResponseDrift.flip (pre h (h/6) (1+x) z) := by
  funext i
  simp [pre,ResponseDrift.flip,lap,map_ofNat]

theorem generator_flip {x : Vec} {z : Tri} {ν : ℝ}
    (he : ∀ i, generatorField x z i = Complex.I * ν * z i) (i : Site) :
    generatorField x (ResponseDrift.flip z) i = Complex.I * (-ν:ℝ) * ResponseDrift.flip z i := by
  have hp : pre 1 (1/6) (1+x) (ResponseDrift.flip z) = ResponseDrift.flip (pre 1 (1/6) (1+x) z) := by
    simpa using pre_flip 1 x z
  have hk : kick (1/30) (ResponseDrift.flip z) i = -kick (1/30) z i := by
    simp only [kick,ResponseDrift.flip,Symmetry.pair_conj]
    ring
  rw [generatorField,hp,hk]
  have hu := congrArg (conj : ℂ → ℂ) (he i)
  simp [generatorField] at hu
  simp [ResponseDrift.flip]
  linear_combination hu

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown}

/-- Both references have their own gauge. For the negative branch all
slice equations are the complex conjugates of the positive ones. -/
theorem witnesses (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH)
    {x : Vec} (hx : ‖x‖ < δ) :
    let z := state (y (h,x))
    let ν := (y (h,x)).2
    F h x (radial (r x)) = radial (r x) ∧
    relative h x z (h*ν) ∧ relative h x (ResponseDrift.flip z) (h*(-ν)) ∧
    |h*ν| < π ∧ 0 < orientation z ∧ orientation (ResponseDrift.flip z) < 0 ∧
    (∀ i, z i ≠ 0 ∧ pre h (h/6) (1+x) z i ≠ 0 ∧
      ResponseDrift.flip z i ≠ 0 ∧ pre h (h/6) (1+x) (ResponseDrift.flip z) i ≠ 0) ∧
    (∑ i, (conj (ref i)*z i).im) = 0 ∧
    0 < ∑ i, (conj (ref i)*z i).re := by
  obtain ⟨_,_,hr,⟨hg,ho⟩,_⟩ := hf.selected h hh x hx
  have he := native hg hr
  dsimp only
  refine ⟨?_,he,?_,hg.2.2,ho,?_,?_,slice hg hr⟩
  · rcases hh.1.eq_or_lt with hz|hp
    · rw [← hz,zero_step]
    exact radial_fixed _ hp (hf.aligned _ hx).1
  · rw [mul_neg]
    exact conjugate_rate he
  · rw [flipped]
    exact neg_neg_of_pos ho
  · intro i
    have hs := state_ne hg i
    have ht := prestage_ne hg i
    rw [pre_flip]
    exact ⟨hs,ht,by simpa [ResponseDrift.flip,state] using hs,by simpa [ResponseDrift.flip,state] using ht⟩

theorem zero_selected (hf : Family δ ρ r y) {x : Vec} (hx : ‖x‖ < δ) :
    let z := state (y (0,x))
    let ν := (y (0,x)).2
    (∀ i, generatorField x z i = Complex.I * ν * z i) ∧
    (∀ i, generatorField x (ResponseDrift.flip z) i = Complex.I * (-ν:ℝ) * ResponseDrift.flip z i) := by
  obtain ⟨_,_,hr,⟨hg,_⟩,_⟩ := hf.selected 0 (by constructor <;> norm_num) x hx
  exact ⟨generator_root hg hr,generator_flip (generator_root hg hr)⟩

end TriOctagon.D1
