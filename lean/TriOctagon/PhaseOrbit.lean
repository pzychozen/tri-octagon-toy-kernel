module

public import TriOctagon.PhaseNative

/-! Every amplitude-only finite iterate has the input jet used in the
first-order phase calculation. The order constants may depend on n. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real Filter Topology
open M2Series (Bound)

def Regular (f : ℝ → J) :=
  ContDiffAt ℝ ⊤ (fun t => (f t).C) 0 ∧
  ContDiffAt ℝ ⊤ (fun t => (f t).X) 0 ∧
  ContDiffAt ℝ ⊤ (fun t => (f t).E) 0 ∧
  ContDiffAt ℝ ⊤ (fun t => (f t).A) 0 ∧
  ContDiffAt ℝ ⊤ (fun t => (f t).D) 0 ∧
  ContDiffAt ℝ ⊤ (fun t => (f t).R) 0

set_option maxHeartbeats 1800000 in
theorem regular_prod {j : ℝ → J} (hj : Regular j) (a ε S : ℝ)
    {b y v : ℝ → ℝ} (hb : ContDiffAt ℝ ⊤ b 0) (hy : ContDiffAt ℝ ⊤ y 0)
    (hv : ContDiffAt ℝ ⊤ v 0) :
    Regular (fun t => prod a ε t S (j t) (b t) (y t) (v t)) := by
  obtain ⟨hc,hx,he,ha,hd,hr⟩ := hj
  simp only [Regular,prod]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> fun_prop

set_option maxHeartbeats 1800000 in
theorem regular_next {j : ℝ → J} (hj : Regular j) (a ε S : ℝ) :
    Regular (fun t => nextJ a ε t S (j t)) := by
  refine regular_prod hj a ε S (b := fun t => B t S (j t))
    (y := fun t => Y t S (j t)) (v := fun t => V t S (j t)) ?_ ?_ ?_
  all_goals
    obtain ⟨hc,hx,he,ha,hd,hr⟩ := hj
    first | unfold B | unfold Y | unfold V
    fun_prop

theorem regular_lift (a ε S : ℝ) (n : ℕ) : Regular (fun t => lift a ε t S n) := by
  induction n with
  | zero =>
    simp only [Regular,lift,Function.iterate_zero_apply,init]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> fun_prop
  | succ n ih =>
    simp only [lift,Function.iterate_succ_apply']
    exact regular_next ih a ε S

theorem expanded {f : ℝ → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    ∃ b c, EvenJ (fun t => f (t^2)) (f 0) b c := by
  let D (u : ℝ → ℝ) := dslope u 0
  have hr := (((hf.analyticAt.dslope 0).dslope 0).dslope 0).continuousAt
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from Filter.tendsto_id).pow 2
  refine ⟨D f 0,D (D f) 0,_,Bound.of_limit (hr.tendsto.comp ht),Eventually.of_forall fun t => ?_⟩
  have he (u : ℝ → ℝ) : u (t^2) = u 0 + t^2*D u (t^2) := by
    simpa [D,add_comm] using (eq_add_of_sub_eq' (show u (t^2)-u 0 = t^2*D u (t^2) by
      simpa [D] using (sub_smul_dslope u 0 (t^2)).symm))
  change f (t^2) = f 0 + t^2*D f 0 + t^4*D (D f) 0 + t^6*D (D (D f)) (t^2)
  rw [he f,he (D f),he (D (D f))]
  ring

def base (g ε φ : ℝ) (n : ℕ) (t : ℝ) := (Native.step ε g 0 1)^[n] (seed t φ)

theorem shape (g ε φ : ℝ) (n : ℕ) :
    ∃ c, Shape (base g ε φ n) (jet (1-3*g) ε n) c φ := by
  let l (t : ℝ) := lift (1-3*g) ε t (sin (3*φ)) n
  have hr : Regular l := regular_lift _ _ _ _
  obtain ⟨hc,hx,he,ha,hd,hw⟩ := hr
  obtain ⟨M,U₀,hc⟩ := expanded hc
  obtain ⟨Us,_,hx⟩ := expanded hx
  obtain ⟨_,_,he⟩ := expanded he
  obtain ⟨B,P,ha⟩ := expanded ha
  obtain ⟨Q,_,hd⟩ := expanded hd
  obtain ⟨_,_,hw⟩ := expanded hw
  have hl : l 0 = jet (1-3*g) ε n := lift_zero _ _ _ _
  rw [hl,(leading _ _ _).1] at hc
  rw [hl] at hx he ha hd hw
  refine ⟨⟨M,Us,U₀,B,P,Q⟩,fun i => ?_⟩
  have h₁ := (hc.add (hx.shift.mul (EvenJ.const (s φ i)))).add
    (he.shift.shift.mul (EvenJ.const (sin (3*φ)*q φ i)))
  have h₂ := ((ha.mul (EvenJ.const (q φ i))).add (hd.shift.mul (EvenJ.const (sin (3*φ))))).add
    (hw.shift.shift.mul (EvenJ.const (sin (3*φ)*s φ i)))
  simp only [base,orbit,state,re,im]
  constructor
  · unfold x u
    convert h₁ using 1
    · funext t; dsimp [l]; ring
    all_goals ring
  · refine ⟨fun t => im (t^2) (sin (3*φ)) (q φ i) (s φ i) (l (t^2)),?_,Eventually.of_forall (fun _ => rfl)⟩
    simp only [im,y,v,w]
    convert h₂ using 1
    · funext t; dsimp [l]; ring
    all_goals ring

end TriOctagon.PhaseResponse
