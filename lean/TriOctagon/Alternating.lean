module

public import TriOctagon.Coherence
public import TriOctagon.Readouts

/-! The H-exchanged quotient lives on the positive slice viewed as a
real hyperplane in the native complex coordinates. The orientation needs
only a nonzero imaginary displacement. The argument is pointwise in μ. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Alternating
open Native Symmetry Readouts
open scoped ComplexConjugate

abbrev Tri := State 3
structure Model where
  ε : ℝ
  g : ℝ
  l : ℝ
  k : Wells 3
  u : Wells 3

def paper (u : Wells 3) (m μ : ℝ) : Model where
  ε := 1/20
  g := 1/5
  l := (1+1/m)/9+μ
  k := fun i => if i = 0 then 1 else
    if i = 1 then 12208964704604097/10000000000000000 else 635310346037241/100000000000000
  u := u

variable (p : Model)
def F := step p.ε p.g p.l p.k
def regular (x : Tri) := ∀ i, pre p.ε p.g p.k x i ≠ 0
def anchor (x : Tri) := ∑ i, (p.u i : ℂ)*x i
def phase (x : Tri) := anchor p x / (‖anchor p x‖ : ℂ)
def gauge (x : Tri) : Tri := rotate (conj (phase p x)) x
def quotient (x : Tri) := gauge p (F p x)

theorem pre_mirror (x : Tri) : pre p.ε p.g p.k (mirror x) = mirror (pre p.ε p.g p.k x) := by
  funext i
  simp [pre,lap,mirror,map_ofNat]

theorem F_mirror (x : Tri) : F p (mirror x) = mirror (F p x) := by
  unfold F step
  rw [pre_mirror]
  funext i
  have hk (v : Tri) : kick p.l (mirror v) i = -kick p.l v i := by
    simp only [kick,mirror,pair_conj]
    ring
  simp only [sync,turn,hk]
  simp [mirror,sync,turn,← Complex.exp_conj]

theorem anchor_mirror (x : Tri) : anchor p (mirror x) = conj (anchor p x) := by
  simp [anchor,mirror]

theorem gauge_mirror (x : Tri) : gauge p (mirror x) = mirror (gauge p x) := by
  funext i
  simp [gauge,rotate,phase,anchor_mirror,mirror]

theorem quotient_mirror (x : Tri) : quotient p (mirror x) = mirror (quotient p x) := by
  rw [quotient,F_mirror,gauge_mirror]; rfl

variable {p} {x : Tri} {c : ℂ}

theorem phase_unit (h : anchor p x ≠ 0) : ‖phase p x‖ = 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem mul_conj (h : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

theorem unframe (h : anchor p x ≠ 0) : rotate (phase p x) (gauge p x) = x := by
  funext i
  rw [rotate,gauge,rotate,← mul_assoc,mul_conj (phase_unit h),one_mul]

def Positive (p : Model) (x : Tri) := ∃ r : ℝ, 0 < r ∧ anchor p x = r

theorem fixed (h : Positive p x) : gauge p x = x := by
  obtain ⟨r,hr,he⟩ := h
  have hu : phase p x = 1 := by
    rw [phase,he,Complex.norm_real,Real.norm_of_nonneg hr.le,div_self (by positivity)]
  funext i
  simp [gauge,rotate,hu]

theorem oriented {e : Wells 3} (h : 0 < ∑ i, e i * (x i).im) : mirror x ≠ x := by
  intro he
  have hi (i) : (x i).im = 0 := by
    have hg := congrArg Complex.im (congrFun he i)
    simp only [mirror,Complex.conj_im] at hg
    linarith
  simp [hi] at h

structure Exchanged (p : Model) (x : Tri) : Prop where
  slice : Positive p x
  live : regular p x
  chart : anchor p (F p x) ≠ 0
  eqn : quotient p x = mirror x
  nonreal : mirror x ≠ x

variable (h : Exchanged p x)

theorem Exchanged.quotient_cycle (h : Exchanged p x) :
    quotient p (quotient p x) = x ∧ quotient p x ≠ x := by
  rw [h.eqn,quotient_mirror,h.eqn]
  exact ⟨by funext i; simp [mirror],h.nonreal⟩

theorem Exchanged.lift (h : Exchanged p x) : F p x = rotate (phase p (F p x)) (mirror x) := by
  conv => rhs; rw [← h.eqn]
  exact (unframe h.chart).symm

theorem Exchanged.other_regular (h : Exchanged p x) : regular p (F p x) := by
  intro i
  have hi := h.live i
  rw [h.lift,pre_rotate _ _ _ _ (phase_unit h.chart),pre_mirror,rotate,mirror]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [phase_unit h.chart]; norm_num)) (by simpa)

theorem Exchanged.primitive (h : Exchanged p x) : F p (F p x) = x ∧ F p x ≠ x := by
  constructor
  · have hr : regular p (mirror x) := by
      intro i
      rw [pre_mirror]
      simpa [mirror] using h.live i
    have hF : F p (rotate (phase p (F p x)) (mirror x)) =
        rotate (phase p (F p x)) (F p (mirror x)) :=
      step_rotate _ _ _ _ _ (phase_unit h.chart) hr
    calc
      F p (F p x) = _ := congrArg (F p) h.lift
      _ = _ := hF
      _ = x := by
        rw [F_mirror]
        conv => lhs; arg 2; rw [h.lift]
        funext i
        simp only [rotate,mirror,map_mul,starRingEnd_self_apply,← mul_assoc,
          mul_conj (phase_unit h.chart),one_mul]
  · intro he
    apply h.quotient_cycle.2
    rw [quotient,he,fixed h.slice]

theorem F_rotate (hx : regular p x) (hc : ‖c‖ = 1) :
    F p (rotate c x) = rotate c (F p x) := step_rotate _ _ _ _ _ hc hx

theorem Exchanged.neutral (h : Exchanged p x) (hc : ‖c‖ = 1) :
    F p (F p (rotate c x)) = rotate c x ∧ F p (rotate c x) ≠ rotate c x := by
  rw [F_rotate h.live hc,F_rotate h.other_regular hc,h.primitive.1]
  refine ⟨rfl,fun he => h.primitive.2 ?_⟩
  funext i
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hc]; norm_num : ‖c‖ ≠ 0))
    (show c*F p x i = c*x i from congrFun he i)

theorem Exchanged.distinct (h : Exchanged p x) :
    Function.Injective (fun c => rotate c x) := by
  apply Coherence.rotate_injective
  intro he
  apply h.nonreal
  rw [he]
  funext i
  simp [mirror]

theorem Exchanged.reversal (h : Exchanged p x) :
    cA (F p x) = -cA x ∧ cB (F p x) = -cB x ∧ cC (F p x) = -cC x ∧
    wx (F p x) = -wx x ∧ wy (F p x) = -wy x ∧ gamma (F p x) = -gamma x := by
  rw [h.lift]
  have hu : Complex.normSq (phase p (F p x)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,phase_unit h.chart,one_pow]
  obtain ⟨hw,hy,hg,_⟩ := common_phase (mirror x) _ hu
  obtain ⟨hw',hy',hg'⟩ := mirror_signed x
  refine ⟨?_,?_,?_,hw.trans hw',hy.trans hy',hg.trans hg'⟩ <;>
    simp [cA,cB,cC,rotate,mirror,area_scale,area_conj,hu]

end TriOctagon.Alternating
