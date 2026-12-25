module

public import TriOctagon.PhaseScale

/-! Analytic operations in the removable chart at the synchronized state. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ} {z : ℂ}

abbrev Smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : ℝ) (z : ℂ) (f : P → E) := ContDiffAt ℂ 1 f (origin φ z)

theorem arg_smooth : AnalyticAt ℂ Complex.arctan 0 := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z*Complex.I) 0 := analyticAt_id.mul analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
  have hd := (hc.add hi).div (hc.sub hi) (by simp)
  exact analyticAt_const.mul (hd.clog (by simp))

theorem root_smooth : AnalyticAt ℂ root 1 :=
  analyticAt_id.cpow analyticAt_const Complex.one_mem_slitPlane

theorem cA (i : Site) : Smooth φ z (fun p => p.1.1 i) :=
  (contDiffAt_apply ℂ (fun _ : Site => ℂ) i _).comp _ contDiffAt_fst.fst

theorem cv (i : Site) : Smooth φ z (fun p => p.2.1 i) :=
  (contDiffAt_apply ℂ (fun _ : Site => ℂ) i _).comp _ contDiffAt_snd.fst

theorem ct : Smooth φ z (fun p => p.1.2) := contDiffAt_fst.snd
theorem cz : Smooth φ z (fun p => p.2.2) := contDiffAt_snd.snd

theorem cb : Smooth φ z (b g) := by unfold Smooth b; fun_prop
theorem cs (i : Site) : Smooth φ z (fun p => scale g ε p i) := by
  unfold Smooth scale
  fun_prop
theorem cB (i : Site) : Smooth φ z (fun p => B g ε p i) := by
  unfold Smooth B total scale
  fun_prop
theorem cC (i : Site) : Smooth φ z (fun p => C g ε p i) := by
  unfold Smooth C total scale
  fun_prop

theorem cr (i : Site) : Smooth φ z (fun p => radius g ε p i) := by
  have e : B g ε (origin φ z) i ^ 2 + ((origin φ z).1.2*C g ε (origin φ z) i)^2 = 1 := by
    rw [show B g ε (origin φ z) i = 1 from B_zeroed g ε (origin φ z) i]
    simp [origin]
  have h := root_smooth
  rw [← e] at h
  have hp : Smooth φ z (fun p => B g ε p i ^ 2 + (p.1.2*C g ε p i)^2) :=
    ((cB i).pow 2).add ((ct.mul (cC i)).pow 2)
  exact h.contDiffAt.comp (origin φ z) (f:=fun p => B g ε p i ^ 2 + (p.1.2*C g ε p i)^2) hp

theorem cw (i j : Site) : Smooth φ z (fun p => wedge g ε p i j) := by
  have hn (k : Site) : radius g ε (origin φ z) k ≠ 0 :=
    (radius_zeroed g ε (origin φ z) k).trans_ne one_ne_zero
  have h : Smooth φ z (fun p => B g ε p i * C g ε p j - B g ε p j * C g ε p i) :=
    ((cB i).mul (cC j)).sub ((cB j).mul (cC i))
  exact h.div ((cr (g:=g) (ε:=ε) i).mul (cr (g:=g) (ε:=ε) j)) (mul_ne_zero (hn i) (hn j))

theorem ch (i j : Site) : Smooth φ z (fun p => harmonic g ε p i j) :=
  (contDiffAt_const.mul (cw i j)).sub ((contDiffAt_const.mul (ct.pow 2)).mul ((cw i j).pow 3))

theorem cd (i : Site) : Smooth φ z (fun p => D g ε p i) := by
  have ga : Smooth φ z (gauge g) := by unfold Smooth gauge b total; fun_prop
  exact (cz.mul (((ch i 0).add (ch i 1)).add (ch i 2))).sub ga

theorem cc (i : Site) : Smooth φ z (fun p => Complex.cos (p.1.2 * D g ε p i)) :=
  Complex.analyticAt_cos.contDiffAt.comp _ (ct.mul (cd i))
theorem sn (i : Site) : Smooth φ z (fun p => Complex.sin (p.1.2 * D g ε p i)) :=
  Complex.analyticAt_sin.contDiffAt.comp _ (ct.mul (cd i))
theorem sc (i : Site) : Smooth φ z (fun p => sinc (p.1.2 * D g ε p i)) :=
  (Complex.analyticAt_sin.dslope 0).contDiffAt.comp _ (ct.mul (cd i))

theorem smooth (hr : b g (origin φ z) ≠ 0) : Smooth φ z (step g ε) := by
  have hx : Smooth φ z (Xstep g ε) := contDiffAt_pi.mpr fun i =>
    (((cB i).mul (cc i)).sub ((ct.mul (cC i)).mul (sn i))).sub contDiffAt_const
  have hy : Smooth φ z (Ystep g ε) := contDiffAt_pi.mpr fun i =>
    (((cC i).mul (cc i)).add (((cB i).mul (cd i)).mul (sc i))).div cb hr
  exact (hx.prodMk (cb.mul ct)).prodMk (hy.prodMk cz)

theorem denominator (φ : ℝ) : project (origin φ z) (perp φ) ≠ 0 := by
  rw [project_origin,(spin_perp φ).1]
  exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)

theorem observe_smooth (φ : ℝ) : Smooth φ z (observe φ) := by
  have hc (v : Vec) : Smooth φ z (fun p => project p v) := by unfold Smooth project det; fun_prop
  have he : -project (origin φ z) (q φ) / project (origin φ z) (perp φ) = 0 := by
    simp [project_origin,(spin_q φ).1]
  have h := arg_smooth
  rw [← he] at h
  exact h.contDiffAt.comp (origin φ z) (f:=fun p => -project p (q φ) / project p (perp φ)) ((hc (q φ)).neg.div (hc (perp φ)) (denominator φ (z:=z)))

end TriOctagon.PhaseScale
