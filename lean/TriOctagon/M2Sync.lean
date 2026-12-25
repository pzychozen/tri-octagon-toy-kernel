module

public import TriOctagon.M2Pre
public import TriOctagon.M2Angles

/-! The formal angle coefficients are those of the genuine harmonic-3
kick, including both neighbors of the same prestage. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology

def Fits (x : U) (f : ℝ → ℝ) (p : FlipJet.Odd) := O3 f (val x p.lin) (val x p.cub)

variable {x : U} {f g : ℝ → ℝ} {p q : FlipJet.Odd}

theorem Fits.add (hf : Fits x f p) (hg : Fits x g q) : Fits x (fun t => f t + g t) (p.add q) :=
  O3.add hf hg
theorem Fits.diff (hf : Fits x f p) (hg : Fits x g q) :
    Fits x (fun t => f t - g t) (p.diff q) := O3.sub hf hg
theorem Fits.scale (hf : Fits x f p) (z : E) :
    Fits x (fun t => val x z * f t) (p.scale z) := O3.scale hf _
theorem Fits.sin (hf : Fits x f p) : Fits x (fun t => Real.sin (f t)) p.sin := by
  have hs : val x 6 = 6 := by rw [val_nat]; norm_num
  simp only [Fits,FlipJet.Odd.sin,val_sub,cube,val_div,val_mul,hs]
  rw [show val x p.lin * val x p.lin * val x p.lin = val x p.lin ^ 3 by ring]
  exact O3.sin hf
theorem Fits.cos (hf : Fits x f p) : E2 (fun t => Real.cos (f t)) 1 (val x p.cos₂) := by
  simp only [FlipJet.Odd.cos₂,FlipJet.sq,val_div,val_neg,val_mul,coefficient_two]
  exact O3.cos hf
theorem Fits.mulEven (hf : Fits x f p) {a b : E} (hg : E2 g (val x a) (val x b)) :
    Fits x (fun t => f t * g t) (p.mulEven a b) := O3.mulEven hf hg
theorem Fits.arg {z : ℝ → ℂ} {a b : E}
    (hr : E2 (fun t => (z t).re) (val x a) (val x b))
    (hi : Fits x (fun t => (z t).im) p) (ha : 0 < val x a) :
    Fits x (fun t => (z t).arg) (p.divEven a b).atan := by
  simp only [Fits,FlipJet.Odd.divEven,FlipJet.Odd.atan,cube,val_div,val_sub,val_mul,
    coefficient_three]
  rw [show val x p.lin / val x a * (val x p.lin / val x a) * (val x p.lin / val x a)
        = (val x p.lin / val x a)^3 by ring]
  exact arg_jet (z:=z) hr hi ha

theorem pre_phase (h : Host x) (fx : Mu x x = x) (v : R) (i : Site) :
    Fits x (fun t => (stage x v t i).arg) (φ v i) := by
  obtain ⟨hr,hi⟩ := pre_jet fx v i
  exact Fits.arg (z:=fun t => stage x v t i) (p:=im v i) (a:=u i) (b:=re₂ v i) hr hi (pos h i)

theorem pre_radius (h : Host x) (fx : Mu x x = x) (v : R) (i : Site) :
    E2 (fun t => ‖stage x v t i‖) (x i) (val x (radius₂ v i)) := by
  obtain ⟨hr,hi⟩ := pre_jet fx v i
  simp only [radius₂,FlipJet.sq,val_add,val_div,val_mul,u,val_coord,coefficient_two]
  exact norm_jet (z:=fun t => stage x v t i) hr hi (pos h i)

theorem harmonic_pair (h : Host x) (fx : Mu x x = x) (v : R) (i j : Site) :
    Fits x (fun t => Native.pair (stage x v t i) (stage x v t j)) (pair v i j) := by
  have H := (((pre_phase h fx v j).diff (pre_phase h fx v i)).scale 3).sin
  rw [coefficient_three] at H
  exact H

theorem lambda_critical (x : U) : (model x).l = val x critical := by
  simp only [model,Alternating.paper,critical,val_div,val_add,val_one,add_zero]
  rw [val_nat]; norm_num

def direction (x : U) (v : R) (i : Site) (t : ℝ) :=
  (stage x v t i).arg + Native.kick (model x).l (stage x v t) i

theorem sync_angle (h : Host x) (fx : Mu x x = x) (v : R) (i : Site) :
    Fits x (direction x v i) (angle v i) := by
  unfold direction Native.kick
  rw [lambda_critical]
  exact (pre_phase h fx v i).add (((harmonic_pair h fx v i (i-1)).add
    (harmonic_pair h fx v i (i+1))).scale critical)

def synced (x : U) (v : R) (t : ℝ) := Alternating.F (model x) (curve x v t)

theorem sync_jet (h : Host x) (fx : Mu x x = x) (v : R) (i : Site) :
    E2 (fun t => (synced x v t i).re) (x i) (val x (real₂ v i)) ∧
    Fits x (fun t => (synced x v t i).im) (imag v i) := by
  have phase := sync_angle h fx v i
  have radius := pre_radius h fx v i
  have hr := radius.mul phase.cos
  rw [mul_one,mul_one] at hr
  have hi := phase.sin.mulEven (a:=u i) (b:=radius₂ v i) radius
  simp only [synced,Alternating.F,Native.step,Native.sync,Native.turn_eq_polar,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  refine ⟨hr,?_⟩
  change Fits x (fun t => ‖stage x v t i‖ * Real.sin (direction x v i t)) (imag v i)
  simp only [mul_comm ‖stage x v _ i‖]
  exact hi

end TriOctagon.M2Series
