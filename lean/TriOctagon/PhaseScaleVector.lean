module

public import TriOctagon.PhaseScaleDisk
public import TriOctagon.Readouts

/-! The factored chirality converges to a nonzero vector of the sum-zero plane. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric

def components (f : Site → Site → ℝ) : Vec := fun i =>
  if i = 0 then f 1 2 else if i = 1 then f 2 0 else f 0 1
def chirality (u : Tri) := components (fun i j => Readouts.area (u i) (u j))
def factored (p : P) := components (fun i j => (det p i j).re)

theorem continuous_factored : Continuous factored := by
  apply continuous_pi
  intro i
  unfold factored components det
  split_ifs <;> fun_prop

theorem dot_project (p : P) (v : Vec) : dot (factored p) v = (project p v).re := by
  simp [dot,factored,components,project,show (1:Site) ≠ 0 by decide,
    show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]

theorem factored_plane (p : P) (hp : p.1 = 0) : sum (factored p) = 0 := by
  simp [sum,factored,components,det,hp,show (1:Site) ≠ 0 by decide,
    show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]

theorem RealInput.chirality {p : P} (h : RealInput p) {c : ℂ}
    (hc : ‖c‖ = 1) : PhaseScale.chirality (Symmetry.rotate c (decode p)) =
    p.1.2.re • factored p := by
  have hx (i : Site) : ((decode p i).re:ℂ) = 1+p.1.1 i :=
    (Fixed.one.add (h.x i)).pairX (h.t.mul (h.v i))
  have hy (i : Site) : ((decode p i).im:ℂ) = p.1.2*p.2.1 i :=
    (Fixed.one.add (h.x i)).pairY (h.t.mul (h.v i))
  have hu (i j : Site) : Readouts.area (c*decode p i) (c*decode p j) =
      p.1.2.re * (det p i j).re := by
    have he : (Readouts.area (decode p i) (decode p j):ℂ) = p.1.2 * det p i j := by
      unfold Readouts.area
      push_cast
      rw [hx,hx,hy,hy]
      unfold det; ring
    rw [Readouts.area_scale,Complex.normSq_eq_norm_sq,hc,one_pow,one_mul]
    simpa [Complex.mul_re,h.t.imag] using congrArg Complex.re he
  funext i
  simp only [PhaseScale.chirality,components,Symmetry.rotate,factored,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> exact hu _ _

theorem Tube.factored_path (T : Tube g ε φ) {t z : ℝ}
    (hw : ((t:ℂ),(z:ℂ)) ∈ T.domain) (ht : t ≠ 0) (n : ℕ) :
    let p := path g ε φ n ((t:ℂ),(z:ℂ))
    chirality (run g ε φ n t z) = (((1-3*g)*(1-9*z))^n*t) • factored p := by
  let p := fun n => path g ε φ n ((t:ℂ),(z:ℂ))
  have he (n : ℕ) : (p n).1.2 = ((((1-3*g)*(1-9*z))^n*t:ℝ):ℂ) := by
    induction n with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ n ih =>
      have hz : (p n).2.2 = z := (T.real_path hw ht n).2.2.1
      rw [show p (n+1) = step g ε (p n) from advance _ _ _ _ _]
      change b g (p n) * (p n).1.2 = _
      rw [b,ih,hz,pow_succ',mul_assoc]
      push_cast
      ring
  obtain ⟨hi,_,_,c,hc,h⟩ := T.real_path hw ht n
  change chirality (run g ε φ n t z) = _ • factored (p n)
  rw [h,hi.chirality hc]
  exact congrArg (fun x : ℝ => x • factored (p n)) (congrArg Complex.re (he n))

theorem Tube.converges (T : Tube g ε φ) {w : ℂ × ℂ} (hw : w ∈ T.domain) :
    ∃ v : Vec, sum v = 0 ∧ 1 ≤ dot v (perp φ) ∧
      Tendsto (fun n => factored (path g ε φ n w)) atTop (𝓝 v) := by
  let p := fun n => path g ε φ n w
  have he (n : ℕ) : dist (p n) (p (n+1)) ≤ (T.k*T.r)*T.s^n := by
    rw [dist_comm,show p (n+1) = step g ε (p n) from advance _ _ _ _ _]
    have h := (T.drift _ (T.stays hw n)).trans
      (mul_le_mul_of_nonneg_left (T.decays hw n) T.hk.le)
    exact h.trans (le_of_eq (by ring))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric T.s (T.k*T.r) T.h1 (f:=p) he)
  have hc := continuous_factored.continuousAt.tendsto.comp hx
  refine ⟨factored x,factored_plane x ?_,?_,hc⟩
  · apply tendsto_nhds_unique ((continuous_fst.tendsto _).comp hx)
    apply squeeze_zero_norm (T.decays hw)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one T.hs.le T.h1).mul_const T.r
  · have hd : Continuous (fun v => dot v (perp φ)) := by unfold dot; fun_prop
    apply ge_of_tendsto ((hd.tendsto _).comp hc)
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply,dot_project]
    exact (T.valid _ (T.stays hw n)).2.2.2.2.1.le

end TriOctagon.PhaseScale
