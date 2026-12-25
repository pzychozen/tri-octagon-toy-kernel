module

public import TriOctagon.Overlap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The fixed PHASE tuple preserves the coherent domain. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bearings
open Native Symmetry
open scoped Real ComplexConjugate

def stage := pre (1/10) (1/60) phaseWells
def coeff (i : ZMod 3) (r : ℝ) := 1 - 1/30 + (phaseWells i - r^2)/10
def frame (a : ℝ) (w : ℂ) := rotor (-a) * w

theorem rotor_add (s t : ℝ) : rotor (s+t) = rotor s * rotor t := by
  rw [rotor,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem rotor_zero : rotor 0 = 1 := by simp [rotor]

theorem in_frame {w : ℂ} {u : ℝ} (h : Lifted w u) (a : ℝ) :
    frame a w = (‖w‖ : ℂ)*rotor (u-a) := by
  rw [frame,sub_eq_add_neg,rotor_add,← mul_assoc,← h,mul_comm]

theorem frame_re {w : ℂ} {u : ℝ} (h : Lifted w u) (a : ℝ) :
    (frame a w).re = ‖w‖ * Real.cos (u-a) := by
  rw [in_frame h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    (rotor_coord _).1]

theorem frame_im {w : ℂ} {u : ℝ} (h : Lifted w u) (a : ℝ) :
    (frame a w).im = ‖w‖ * Real.sin (u-a) := by
  rw [in_frame h,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    (rotor_coord _).2]

theorem pair_lifted {x y : ℂ} {s t : ℝ} (hx : Lifted x s) (hy : Lifted y t)
    (hxn : x ≠ 0) (hyn : y ≠ 0) : pair x y = Real.sin (3*(t-s)) := by
  have he (w : ℂ) (u : ℝ) (hw : Lifted w u) (hn : w ≠ 0) :
      rotor w.arg = rotor u := by
    apply mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hn : (‖w‖:ℂ) ≠ 0)
    exact (Complex.norm_mul_exp_arg_mul_I w).trans hw
  have hs : rotor (y.arg-x.arg) = rotor (t-s) := by
    apply mul_right_cancel₀ (show rotor x.arg ≠ 0 from Complex.exp_ne_zero _)
    rw [← rotor_add,sub_add_cancel,he x s hx hxn,← rotor_add,sub_add_cancel,he y t hy hyn]
  have him := congrArg Complex.im hs
  rw [(rotor_coord _).2,(rotor_coord _).2] at him
  rw [pair,Real.sin_three_mul,Real.sin_three_mul,him]

theorem phaseWells_bounds (i : ZMod 3) : 999/1000 ≤ phaseWells i ∧ phaseWells i ≤ 1001/1000 := by
  unfold phaseWells
  split_ifs <;> norm_num

theorem coeff_bounds (i : ZMod 3) {r : ℝ} (hr : r ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    0 < coeff i r ∧ 88701/100000 ≤ coeff i r*r ∧ coeff i r*r ≤ 312103/300000 := by
  obtain ⟨hk,hk'⟩ := phaseWells_bounds i
  obtain ⟨hl,hu⟩ := hr
  have hlo : 0 ≤ (r-9/10) * (1-1/30 + (phaseWells i - (r^2+r*(9/10)+(9/10)^2))/10) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hhi : 0 ≤ (11/10-r) * (1-1/30 + (phaseWells i - (r^2+r*(11/10)+(11/10)^2))/10) :=
    mul_nonneg (by linarith) (by nlinarith)
  unfold coeff
  exact ⟨by nlinarith,by linarith,by linarith⟩

theorem stage_eq (x : Tri) (i : ZMod 3) :
    stage x i = (coeff i ‖x i‖:ℂ)*x i + (x (i-1)+x (i+1))/60 := by
  rw [stage,pre,lap,coeff]
  push_cast
  ring

theorem stage_in_frame (x : Tri) (i : ZMod 3) (a : ℝ) :
    frame a (stage x i) =
      (coeff i ‖x i‖:ℂ)*frame a (x i) + (frame a (x (i-1))+frame a (x (i+1)))/60 := by
  rw [stage_eq]
  unfold frame
  ring

theorem stage_re (x : Tri) (i : ZMod 3) (a : ℝ) :
    (frame a (stage x i)).re =
      coeff i ‖x i‖ * (frame a (x i)).re +
        ((frame a (x (i-1))).re+(frame a (x (i+1))).re)/60 := by
  rw [stage_in_frame, show (60:ℂ) = ((60:ℝ):ℂ) by norm_num,Complex.add_re,Complex.div_ofReal_re,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem stage_im (x : Tri) (i : ZMod 3) (a : ℝ) :
    (frame a (stage x i)).im =
      coeff i ‖x i‖ * (frame a (x i)).im +
        ((frame a (x (i-1))).im+(frame a (x (i+1))).im)/60 := by
  rw [stage_in_frame, show (60:ℂ) = ((60:ℝ):ℂ) by norm_num,Complex.add_im,Complex.div_ofReal_im,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem amplitude {x : Tri} (hx : Admitted x) (i : ZMod 3) :
    ‖x i‖ ∈ Set.Icc (9/10 : ℝ) (11/10) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨(ha i).1,(ha i).2.1⟩

theorem projection {x : Tri} (hx : Admitted x) {a b u : ℝ}
    (ha : Arc x a b) (hw : b-a ≤ π/12) (hu : u ∈ Set.Icc a b) (i : ZMod 3) :
    9/20 ≤ (frame u (x i)).re := by
  obtain ⟨v,⟨hv1,hv2⟩,hv⟩ := ha i
  obtain ⟨hu1,hu2⟩ := hu
  have hcos : 1/2 ≤ Real.cos (v-u) := by
    have ht : |v-u| ≤ π/3 := abs_le.mpr
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    simpa only [Real.cos_pi_div_three, Real.cos_abs] using
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos] : π/3 ≤ π) ht
  rw [frame_re hv]
  nlinarith [(amplitude hx i).1]

theorem stage_bounds {x : Tri} (hx : Admitted x) (i : ZMod 3) :
    ‖stage x i‖ ∈ Set.Icc (9/10 : ℝ) (11/10) := by
  obtain ⟨hc,hl,hh⟩ := coeff_bounds i (amplitude hx i)
  constructor
  · obtain ⟨a,ha⟩ := admitted_arc hx
    obtain ⟨u,hu,he⟩ := ha i
    have hp := projection hx ha (by linarith) hu
    have hr := Complex.re_le_norm (frame u (stage x i))
    rw [stage_re, frame_re he, sub_self, Real.cos_zero,mul_one] at hr
    have hn : ‖frame u (stage x i)‖ = ‖stage x i‖ := by rw [frame,norm_mul,rotor_norm,one_mul]
    rw [hn] at hr
    linarith [hp (i-1),hp (i+1)]
  · rw [stage_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,norm_div]
    have hn : ‖(60:ℂ)‖ = 60 := by norm_num
    rw [hn]
    linarith [norm_add_le (x (i-1)) (x (i+1)),(amplitude hx (i-1)).2,
      (amplitude hx (i+1)).2]

theorem stage_nonzero {x : Tri} (hx : Admitted x) (i : ZMod 3) : stage x i ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [(stage_bounds hx i).1])

theorem frame_lift (w : ℂ) (a : ℝ) : Lifted w (a+(frame a w).arg) := by
  have h := Complex.norm_mul_exp_arg_mul_I (frame a w)
  have hn : ‖frame a w‖ = ‖w‖ := by rw [frame,norm_mul,rotor_norm,one_mul]
  rw [hn] at h
  change (‖w‖:ℂ)*rotor (frame a w).arg = frame a w at h
  rw [Lifted,rotor_add,mul_left_comm (‖w‖:ℂ),h,frame,← mul_assoc,← rotor_add,
    add_neg_cancel,rotor_zero,one_mul]

theorem stage_arc {x : Tri} (hx : Admitted x) {a b : ℝ}
    (ha : Arc x a b) (hw : b-a ≤ π/12) : Arc (stage x) a b := by
  intro i
  have hc := (coeff_bounds i (amplitude hx i)).1
  have hab : a ≤ b := by
    obtain ⟨_,⟨hl,hr⟩,_⟩ := ha i
    exact hl.trans hr
  have hn (j : ZMod 3) : 0 ≤ (frame a (x j)).im := by
    obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := ha j
    rw [frame_im hu]
    exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith [Real.pi_pos]))
  have hp (j : ZMod 3) : (frame b (x j)).im ≤ 0 := by
    obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := ha j
    rw [frame_im hu, ← neg_neg (u-b), Real.sin_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (neg_nonpos.mpr
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))
  have hleft : 0 ≤ (frame a (stage x i)).im := by
    rw [stage_im]
    exact add_nonneg (mul_nonneg hc.le (hn i))
      (div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num))
  have hright : (frame b (stage x i)).im ≤ 0 := by
    rw [stage_im]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le (hp i))
      (div_nonpos_of_nonpos_of_nonneg (add_nonpos (hp _) (hp _)) (by norm_num))
  have hpos : 0 < (frame a (stage x i)).re := by
    have hpr (j : ZMod 3) : 0 < (frame a (x j)).re :=
      lt_of_lt_of_le (by norm_num) (projection hx ha hw ⟨le_rfl,hab⟩ j)
    rw [stage_re]
    exact add_pos (mul_pos hc (hpr i)) (div_pos (add_pos (hpr _) (hpr _)) (by norm_num))
  have hl := Complex.arg_nonneg_iff.mpr hleft
  have ht := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  refine ⟨_, ⟨le_add_of_nonneg_right hl, ?_⟩, frame_lift (stage x i) a⟩
  by_contra! hbad
  rw [frame_im (frame_lift (stage x i) a)] at hright
  exact (not_lt_of_ge hright) (mul_pos (norm_pos_iff.mpr (stage_nonzero hx i))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])))

/-! On a narrow interval, 3√2/2 ≤ d/dx sin(3x) ≤ 3. -/

def rate : ℝ := Real.sqrt 2/200

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_small : 0 ≤ 1-2/100-rate := by
  unfold rate
  linarith [Shell.sqrt2_bounds.2]

theorem sine_slope {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ π/12) :
    300*rate*d ≤ Real.sin (3*d) ∧ Real.sin (3*d) ≤ 3*d := by
  rcases hd.eq_or_lt with rfl|hp
  · simp
  obtain ⟨c,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
    (show 0 < 3*d by linarith) Real.continuous_sin.continuousOn
    (fun t _ => Real.hasDerivAt_sin t)
  rw [Real.sin_zero,sub_zero,sub_zero,eq_div_iff (by linarith)] at he
  have hs := Real.cos_le_cos_of_nonneg_of_le_pi hl.le
    (by linarith [Real.pi_pos] : π/4 ≤ π) (by linarith)
  rw [Real.cos_pi_div_four] at hs
  unfold rate
  constructor <;> nlinarith [Real.cos_le_one c]

theorem sine_lower {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : u ≤ π/12) (h2 : v ≤ π/12) :
    300*rate*v-3*u ≤ Real.sin (3*(v-u)) := by
  have hs : 300*rate ≤ 3 := by unfold rate; linarith [Shell.sqrt2_bounds.2]
  rcases le_total u v with h|h
  · have hd := (sine_slope (show 0 ≤ v-u by linarith) (by linarith)).1
    nlinarith
  · have hd := (sine_slope (show 0 ≤ u-v by linarith) (by linarith)).2
    rw [← neg_sub u v,mul_neg,Real.sin_neg]
    nlinarith

def totalAngle (θ : Wells 3) := θ 0 + θ 1 + θ 2

def outputAngle (θ : Wells 3) (i : ZMod 3) :=
  θ i + (1/300)*(Real.sin (3*(θ (i-1)-θ i)) + Real.sin (3*(θ (i+1)-θ i)))

theorem total_at (θ : Wells 3) (i : ZMod 3) :
    totalAngle θ = θ i + θ (i-1) + θ (i+1) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl
  · change θ 0 + θ 1 + θ 2 = θ 0 + θ 2 + θ 1
    ring
  · change θ 0 + θ 1 + θ 2 = θ 1 + θ 0 + θ 2
    ring
  · change θ 0 + θ 1 + θ 2 = θ 2 + θ 1 + θ 0
    ring

theorem angle_lower (θ : Wells 3) {a b : ℝ} (h : ∀ i, θ i ∈ Set.Icc a b)
    (hw : b-a ≤ π/12) (i : ZMod 3) :
    a + rate*(totalAngle θ-3*a) ≤ outputAngle θ i := by
  have he (j : ZMod 3) :
      300*rate*(θ j-a)-3*(θ i-a) ≤ Real.sin (3*(θ j-θ i)) := by
    have hl (p : ZMod 3) := sub_nonneg.mpr (h p).1
    have hu (p : ZMod 3) : θ p - a ≤ π/12 := by linarith [(h p).2]
    simpa only [sub_sub_sub_cancel_right] using sine_lower (hl i) (hl j) (hu i) (hu j)
  rw [total_at θ i,outputAngle]
  linarith [he (i-1),he (i+1),mul_nonneg rate_small (sub_nonneg.mpr (h i).1)]

theorem angle_upper (θ : Wells 3) {a b : ℝ} (h : ∀ i, θ i ∈ Set.Icc a b)
    (hw : b-a ≤ π/12) (i : ZMod 3) :
    outputAngle θ i ≤ b - rate*(3*b-totalAngle θ) := by
  have hn (j : ZMod 3) : -θ j ∈ Set.Icc (-b) (-a) :=
    ⟨neg_le_neg (h j).2,neg_le_neg (h j).1⟩
  have hl := angle_lower (fun j => -θ j) hn (by linarith) i
  have he : outputAngle (fun j => -θ j) i = -outputAngle θ i := by
    simp only [outputAngle,neg_sub_neg,← neg_sub (θ (i-1)) (θ i),
      ← neg_sub (θ (i+1)) (θ i),mul_neg,Real.sin_neg]
    ring
  rw [he] at hl
  unfold totalAngle at hl ⊢
  linarith

theorem output_lift {x : Tri} (hx : Admitted x) {θ : Wells 3}
    (hθ : ∀ i, Lifted (stage x i) (θ i)) (i : ZMod 3) :
    Lifted (phaseStep x i) (outputAngle θ i) := by
  have he : outputAngle θ i = θ i + kick (1/300) (stage x) i := by
    rw [outputAngle,kick,pair_lifted (hθ i) (hθ (i-1)) (stage_nonzero hx _)
      (stage_nonzero hx _), pair_lifted (hθ i) (hθ (i+1)) (stage_nonzero hx _)
      (stage_nonzero hx _)]
  have hn : ‖phaseStep x i‖ = ‖stage x i‖ := norm_step _ _ _ _ _ _
  rw [Lifted,he,hn,rotor_add,← mul_assoc,← show stage x i = _ from hθ i]
  rfl

theorem nested_arc {x : Tri} (hx : Admitted x) {a b : ℝ}
    (ha : Arc x a b) (hw : b-a ≤ π/12) :
    ∃ u v : ℝ, a ≤ u ∧ v ≤ b ∧ v-u ≤ (1-3*Real.sqrt 2/200)*(b-a) ∧
      Arc (phaseStep x) u v := by
  have he := stage_arc hx ha hw
  unfold Arc at he
  choose θ hθ using he
  have hi (i : ZMod 3) := (hθ i).1
  refine ⟨a + rate*(totalAngle θ-3*a), b - rate*(3*b-totalAngle θ), ?_, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg rate_pos.le (by
      unfold totalAngle; linarith [(hi 0).1,(hi 1).1,(hi 2).1]))
  · exact sub_le_self _ (mul_nonneg rate_pos.le (by
      unfold totalAngle; linarith [(hi 0).2,(hi 1).2,(hi 2).2]))
  · exact le_of_eq (by unfold rate; ring)
  · exact fun i => ⟨outputAngle θ i,⟨angle_lower θ hi hw i, angle_upper θ hi hw i⟩,
      output_lift hx (fun j => (hθ j).2) i⟩

theorem phase_invariant {x : Tri} (hx : Admitted x) : Admitted (phaseStep x) := by
  obtain ⟨a,ha⟩ := admitted_arc hx
  obtain ⟨u,v,hu,hv,_,hh⟩ := nested_arc hx ha (by linarith)
  refine ⟨a,fun i => ?_⟩
  obtain ⟨t,⟨ht1,ht2⟩,ht⟩ := hh i
  have hn : ‖phaseStep x i‖ = ‖stage x i‖ := norm_step _ _ _ _ _ _
  have he : ‖phaseStep x i‖ ∈ Set.Icc (9/10 : ℝ) (11/10) := hn.symm ▸ stage_bounds hx i
  exact ⟨he.1,he.2,t,⟨hu.trans ht1,ht2.trans hv⟩,ht⟩

/-- No unproved dynamical assumptions remain in the PHASE input structure. -/
theorem phase_inputs : PhaseInputs where
  chart := ⟨fun _ hx i => stage_nonzero hx i, fun _ hx => phase_invariant hx⟩
  nesting := fun _ _ _ hx ha hw => nested_arc hx ha hw

theorem exact_history {x : Tri} (hx : Admitted x) (t : ℕ) :
    phaseStep^[t] x = rotate (anchor x * accumulated phaseStep (keep x) t)
      (rep ((next phaseStep)^[t] (keep x))) := phase_history phase_inputs hx t

theorem exact_overlap {x : Tri} (hx : Admitted x) :
    (inner x (phaseStep x)).arg =
      (increment phaseStep (keep x)).arg + (correction phaseStep (keep x)).arg :=
  phase_overlap phase_inputs hx

theorem exact_nonidentity :
    (inner witness (phaseStep witness)).arg ≠ (increment phaseStep (keep witness)).arg :=
  phase_nonidentity phase_inputs

end TriOctagon.Bearings
