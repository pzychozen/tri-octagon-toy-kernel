module
public import TriOctagon.LoopScope

/-! GM05 §5. A witness for the missing response law using the actual
Fourier launch. This is a one-step identifiability test. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LoopScope
open Readouts Loops Shell Equivariance
open scoped ComplexConjugate

/-- Reflect the common coordinate after conjugation. The channel area
vector then reflects through the plane normal to (1,1,1). -/
def reverseHidden (z : Triad) : Triad := fun i =>
  conj (z i - ((2/3:ℝ):ℂ) * (z 0 + z 1 + z 2))

theorem involution (z : Triad) : reverseHidden (reverseHidden z) = z := by
  funext i
  simp [reverseHidden,map_ofNat]
  ring

theorem same_intensity (z : Triad) : intensity (reverseHidden z) = intensity z := by
  simp only [intensity,reverseHidden,Complex.normSq_apply,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem normal_reflection (z : Triad) :
    channels (reverseHidden z) = channels z - common (2*gamma z/3) := by
  simp only [channels,cA,cB,cC,Readouts.area,reverseHidden,gamma,common,
    Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨by ring,by ring,by ring⟩

theorem invisible (z : Triad) :
    W (reverseHidden z) = W z ∧ gamma (reverseHidden z) = -gamma z := by
  have hc : T (common (2*gamma z/3)) = 0 := (kernel _).mpr ⟨_,rfl⟩
  constructor
  · rw [W,normal_reflection,map_sub,hc,sub_zero]
    rfl
  · change total (channels (reverseHidden z)) = _
    rw [normal_reflection]
    simp only [total,common,channels,gamma,Prod.fst_sub,Prod.snd_sub]
    ring

theorem phase_obstruction {z : Triad} (hz : gamma z ≠ 0)
    {c : ℂ} (hc : Complex.normSq c = 1) : reverseHidden z ≠ Symmetry.rotate c z := by
  intro e
  have hg : gamma (Symmetry.rotate c z) = gamma z := (common_phase z c hc).2.2.1
  rw [← e,(invisible z).2] at hg
  exact hz (by linarith)

theorem fourier_hidden : gamma (Bearings.phaseStep Magnetic.input) ≠ 0 := by
  rw [show Bearings.phaseStep Magnetic.input = Magnetic.endpoint from Magnetic.native_step _]
  have h₁ : (2:ZMod 3) ≠ 0 := by decide
  have h₂ : (2:ZMod 3) ≠ 1 := by decide
  norm_num [gamma,cA,cB,cC,Readouts.area,Magnetic.endpoint,Magnetic.input,Magnetic.gain,h₁,h₂]
  have h : 0 < Real.sqrt 3 := by positivity
  linarith


/-- An alternative readout-compatible law, used solely to exhibit
nonuniqueness. It branches on a signed scalar without changing F itself. -/
def exampleStep (s : ℝ) (x : Triad) : Triad :=
  if s < 0 then reverseHidden (Bearings.phaseStep x) else Bearings.phaseStep x

theorem in_silence : exampleStep 0 = Bearings.phaseStep := by
  funext x
  simp [exampleStep]

theorem same_launch (s : ℝ) (x : Triad) (a : ℝ) (j : Point) :
    let y := Bearings.phaseStep x
    let z := exampleStep s x
    intensity z = intensity y ∧ W z = W y ∧
      jump a j (W x) (W z) = jump a j (W x) (W y) := by
  dsimp only [exampleStep]
  split
  · rw [same_intensity,(invisible _).1]
    exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

/-- The two signs produce intrinsically different registered triads with
the same intensity, planar moment, three means and positive launch work. -/
theorem sign_ambiguity {s L a : ℝ} (hs : 0 < s) (hL : 0 < L) (ha : a ≠ 0) :
    let x := Magnetic.input
    let y := exampleStep s x
    let z := exampleStep (-s) x
    let launchAt := fun v => jump a 0 (W x) (W v)
    intensity z = intensity y ∧ W z = W y ∧
    launchAt z = launch a ∧ launchAt y = launch a ∧
    energy L (launchAt z) = energy L (launchAt y) ∧ 0 < energy L (launchAt z) ∧
    gamma z = -gamma y ∧ gamma y ≠ 0 ∧
    ∀ c : ℂ, Complex.normSq c = 1 → z ≠ Symmetry.rotate c y := by
  intro x y z launchAt
  have hy : y = Bearings.phaseStep x := ite_eq_right (not_lt.mpr hs.le)
  have hz : z = reverseHidden (Bearings.phaseStep x) := ite_eq_left (by linarith : -s < 0)
  obtain ⟨_,_,hj⟩ := same_launch (-s) x a 0
  have hy' : launchAt y = launch a := by
    rw [hy]
    exact (fourier a).2
  have hz' : launchAt z = launch a := hj.trans (fourier a).2
  rw [hz',hy',hz,hy]
  exact ⟨same_intensity _,(invisible _).1,rfl,rfl,rfl,(signed_cost hL ha).1,(invisible _).2,
    fourier_hidden,fun _ hc => phase_obstruction fourier_hidden hc⟩

end TriOctagon.LoopScope
