module

public import TriOctagon.MomentLaw
public import TriOctagon.Switch
public import TriOctagon.Overlap
public import TriOctagon.FourierBox
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! GM02-P1 and GM03-P1. A frozen-pose pair driven along the two actual native
increments. The dictionary, spatial interaction and store law are premises. -/

@[expose] public section
noncomputable section
namespace TriOctagon.StaticLoad
open Stores MomentLaw Readouts Bearings

abbrev Bodies := Triad × Triad

/-- The manuscript uses one baseline mass. The derivation notes allow separate
baselines. Orthogonality suffices for the identities, including proper poses. -/
structure Data where
  m₁ : ℝ
  m₂ : ℝ
  α : ℝ
  κ : ℝ
  G : ℝ
  C : ℝ
  r : ℝ
  n : V
  R₁ : Pose
  R₂ : Pose
  S : ℝ
  T : ℝ
  hm₁ : 0 ≤ m₁
  hm₂ : 0 ≤ m₂
  ha : 0 < α
  hG : 0 < G
  hC : 0 < C
  hr : 0 < r
  unit : dot n n = 1
  h₁ : Orthogonal R₁
  h₂ : Orthogonal R₂
  hS : 0 < S
  hT : 0 < T

variable (D : Data)

def source (m₀ : ℝ) (R : Pose) (x : Triad) : Source :=
  (mass m₀ D.α x,moment R D.κ x)

def first (q : Bodies) := source D D.m₁ D.R₁ q.1
def second (q : Bodies) := source D D.m₂ D.R₂ q.2

def pair (q : Bodies) := energy D.G D.C D.r D.n (first D q) (second D q)

theorem native (q : Triad) (i : ZMod 3) :
    let v := Native.pre (1/10) (1/60) npcWells q
    v i = q i + ((1/10 : ℝ):ℂ) * q i * ((npcWells i : ℂ) - (‖q i‖:ℂ)^2) +
      ((1/60 : ℝ):ℂ)*(Graph.total q - 3*q i) ∧
    phaseStep q i = v i * Complex.exp ((↑(Native.kick (1/300) v i):ℂ)*Complex.I) := by
  exact ⟨by dsimp only [Native.pre]; rw [Graph.lap_total],rfl⟩

/-- The interaction is counted once, including when both sources move. -/
theorem dictionary (q : Bodies) :
    pair D q = -(D.G * (D.m₁ + D.α*intensity q.1) * (D.m₂ + D.α*intensity q.2)) / D.r +
      dipole D.C D.r D.n (D.κ • D.R₁ (Magnetic.axial q.1)) (D.κ • D.R₂ (Magnetic.axial q.2)) := by
  simp only [pair,energy,first,second,source,mass,moment,Work.gravity,dipole]
  ring

theorem work (q q' : Bodies) :
    pair D q' - pair D q =
    charge (first D q) (first D q')
      (mean (field D.G D.C D.r D.n (second D q)) (field D.G D.C D.r D.n (second D q'))) +
    charge (second D q) (second D q')
      (mean (field D.G D.C D.r D.n (first D q)) (field D.G D.C D.r D.n (first D q'))) :=
  simultaneous _ _ _ _ _ _ _ _

private theorem area_smooth (i j : ZMod 3) :
    ContDiff ℝ 1 (fun x : Triad => area (x i) (x j)) := by
  have a (k : ZMod 3) : ContDiff ℝ 1 (fun x : Triad => (x k).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) k)
  have b (k : ZMod 3) : ContDiff ℝ 1 (fun x : Triad => (x k).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) k)
  exact ((a i).mul (b j)).sub ((a j).mul (b i))

theorem source_smooth (m₀ : ℝ) (R : Pose) : ContDiff ℝ 1 (source D m₀ R) := by
  have hw : ContDiff ℝ 1 Magnetic.axial := by
    rw [contDiff_pi]
    intro i
    unfold Magnetic.axial
    by_cases h : i = 0
    · simp only [h,ite_true]
      exact (area_smooth 2 0).sub (((area_smooth 1 2).add (area_smooth 0 1)).div_const _)
    by_cases h' : i = 1
    · simp only [ite_eq_right h,ite_eq_left h']
      exact ((contDiff_const.mul ((area_smooth 0 1).sub (area_smooth 1 2))).div_const _)
    · simp only [ite_eq_right h,ite_eq_right h']
      exact contDiff_const
  have hi (i : ZMod 3) : ContDiff ℝ 1 (fun x : Triad => Complex.normSq (x i)) := by
    have a : ContDiff ℝ 1 (fun x : Triad => (x i).re) :=
      Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) i)
    have b : ContDiff ℝ 1 (fun x : Triad => (x i).im) :=
      Complex.imCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℂ) i)
    simp only [Complex.normSq_apply]
    exact (a.mul a).add (b.mul b)
  have hm : ContDiff ℝ 1 (mass m₀ D.α) :=
    contDiff_const.add (contDiff_const.mul (((hi 0).add (hi 1)).add (hi 2)))
  have hμ : ContDiff ℝ 1 (moment R D.κ) :=
    (R.toContinuousLinearMap.contDiff.comp hw).const_smul D.κ
  exact hm.prodMk hμ

theorem pair_smooth : ContDiff ℝ 1 (pair D) := by
  have ha : ContDiff ℝ 1 (first D) := (source_smooth D _ _).comp contDiff_fst
  have hb : ContDiff ℝ 1 (second D) := (source_smooth D _ _).comp contDiff_snd
  have h (i : Fin 3) : ContDiff ℝ 1 (fun q => (first D q).2 i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).comp ha.snd
  have k (i : Fin 3) : ContDiff ℝ 1 (fun q => (second D q).2 i) :=
    (contDiff_apply ℝ (fun _ => ℝ) i).comp hb.snd
  have h₁ := ha.fst
  have h₂ := hb.fst
  unfold pair energy Work.gravity dot
  fun_prop

def left (q : Bodies) : Bodies := (phaseStep q.1 - q.1,0)
def right (q : Bodies) : Bodies := (0,phaseStep q.2 - q.2)
def reached (q : Bodies) (s t : ℝ) : Bodies :=
  (advance q.1 (phaseStep q.1) s,advance q.2 (phaseStep q.2) t)

theorem frozen (q : Bodies) (s t : ℝ) :
    q + (s • left q + t • right q) = reached q s t := by
  ext <;> simp [reached,left,right,advance]

def jac (q : Bodies) (s t u : ℝ) :=
  fderiv ℝ (pair D) (segment q s t (left q) (right q) u)

theorem jac_cont (q : Bodies) (s t : ℝ) : Continuous (jac D q s t) := by
  apply (pair_smooth D).continuous_fderiv one_ne_zero |>.comp
  unfold Stores.segment
  fun_prop

theorem actual_work (q : Bodies) (s t : ℝ) :
    pair D (reached q s t) - pair D q =
      s*line (jac D q s t) (left q) + t*line (jac D q s t) (right q) := by
  rw [← frozen]
  exact path_work (pair D) (jac D q s t) q (left q) (right q) s t (jac_cont D q s t)
    (fun _ _ => ((pair_smooth D).differentiable one_ne_zero _).hasFDerivAt)

/-- Solving the two load equations is a separate hypothesis. -/
def Fits (η : ℝ) (q : Bodies) (h k s t : ℝ) :=
  residual η D.S h s (line (jac D q s t) (left q)) = 0 ∧
  residual η D.T k t (line (jac D q s t) (right q)) = 0

theorem feedback (η : ℝ) (q : Bodies) (h k s t : ℝ) :
    Fits D η q h k s t ↔
      (nextStore h s = h-η/D.S*line (jac D q s t) (left q) ∧ s = (h+nextStore h s)/2) ∧
      (nextStore k t = k-η/D.T*line (jac D q s t) (right q) ∧ t = (k+nextStore k t)/2) := by
  rw [Fits,feedback_iff D.hS,feedback_iff D.hT]

theorem loaded {q : Bodies} {η h k s t : ℝ} (hs : Fits D η q h k s t) :
    total η D.S D.T (pair D (reached q s t)) (nextStore h s) (nextStore k t) =
    total η D.S D.T (pair D q) h k := by
  rw [← frozen]
  exact conservation (pair D) (jac D q s t) q (left q) (right q) s t
    D.hS D.hT η h k (jac_cont D q s t)
    (fun _ _ => ((pair_smooth D).differentiable one_ne_zero _).hasFDerivAt) hs.1 hs.2

theorem off (q : Bodies) (h k s t : ℝ) : Fits D 0 q h k s t ↔ s = h ∧ t = k := by
  rw [Fits,nonneutral,nonneutral]

theorem neutral_step (q : Bodies) :
    Fits D 0 q 1 1 1 1 ∧ reached q 1 1 = (phaseStep q.1,phaseStep q.2) := by
  simp [off,reached,advance]

theorem matched_step (q : Bodies) (s t : ℝ) {a b u v : ℝ}
    (previous : Fits D 0 q (nextStore 1 s) (nextStore 1 t) a b)
    (fresh : Fits D 0 q 1 1 u v) :
    let x := reached q a b
    let y := reached q u v
    y = (phaseStep q.1,phaseStep q.2) ∧
    Switch.Matches q.1 x.1 y.1 s ∧ Switch.Matches q.2 x.2 y.2 t := by
  obtain ⟨h₁,h₂⟩ := Switch.matched q.1 (phaseStep q.1) previous.1 fresh.1
  obtain ⟨h₃,h₄⟩ := Switch.matched q.2 (phaseStep q.2) previous.2 fresh.2
  exact ⟨Prod.ext h₁ h₃,h₂,h₄⟩

def fourier : Bodies := (Magnetic.input, Magnetic.input)

theorem fourier_path (s t : ℝ) :
    reached fourier s t = (FourierBox.path s, FourierBox.path t) := by
  have h : phaseStep Magnetic.input = Magnetic.endpoint := Magnetic.native_step (1/300)
  simp only [fourier,reached,advance,h,FourierBox.path]

/-- GM03 uses zero baselines, identity poses and one common energy scale S.
This derives the normalized polynomial for arbitrary native gains s and t. -/
theorem fourier_pair (hm : D.m₁ = 0) (hn : D.m₂ = 0)
    (ha : D.R₁ = LinearMap.id) (hb : D.R₂ = LinearMap.id) (η s t : ℝ) :
    η/D.S * pair D (reached fourier s t) =
      FourierBox.pair (η*D.G*D.α^2/(D.S*D.r)) (η*D.C*D.κ^2/(D.S*D.r^3))
        (D.n 0) (D.n 1) s t := by
  rw [fourier_path,dictionary,hm,hn,ha,hb]
  norm_num [dipole,dot,Magnetic.axial,FourierBox.pair,
    (FourierBox.native_path s).1,(FourierBox.native_path s).2.1,
    (FourierBox.native_path s).2.2,(FourierBox.native_path t).1,
    (FourierBox.native_path t).2.1,(FourierBox.native_path t).2.2]
  ring

theorem exposed_copy {η s t a b u v : ℝ} (onStep : Fits D η fourier 1 1 s t)
    (exposed : Fits D 0 (reached fourier s t) (nextStore 1 s) (nextStore 1 t) a b)
    (copy : Fits D 0 (reached fourier s t) 1 1 u v) :
    let q := reached fourier s t
    let x := reached q a b
    let y := reached q u v
    total η D.S D.T (pair D q) (nextStore 1 s) (nextStore 1 t) =
      total η D.S D.T (pair D fourier) 1 1 ∧
    y = (phaseStep q.1,phaseStep q.2) ∧
    Switch.Matches q.1 x.1 y.1 s ∧ Switch.Matches q.2 x.2 y.2 t :=
  ⟨loaded D onStep,matched_step D _ _ _ exposed copy⟩

end TriOctagon.StaticLoad
