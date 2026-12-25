module

public import TriOctagon.Ports
public import TriOctagon.Recirc

/-! Signed work on nonuniform incoming profiles and the active exchange
counterexample to tracking. The port time and the impulse are distinct. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Loops
open MeasureTheory Shell Equivariance
variable {S : Type*} [MeasurableSpace S] {m : Measure S} [IsFiniteMeasure m]

structure Profile (m : Measure S) (r : S → ℝ) (j : ℝ) : Prop where
  first : Integrable r m
  second : Integrable (fun s => r s ^ 2) m
  mean : ∫ s, r s ∂m = m.real Set.univ * j

theorem uniform {r : S → ℝ} {j : ℝ} (h : Profile m r j) (d : ℝ) :
    Profile m (fun s => r s+d) (j+d) ∧
    (∀ s, r s+d-(j+d) = r s-j) ∧ ∫ s, (r s-j) ∂m = 0 := by
  refine ⟨⟨h.first.add (integrable_const d),?_,?_⟩,fun s => by ring,?_⟩
  · simp_rw [add_sq,mul_assoc]
    exact (h.second.add ((h.first.mul_const d).const_mul 2)).add (integrable_const _)
  · rw [integral_add h.first (integrable_const _),integral_const,h.mean,smul_eq_mul,mul_add]
  · rw [integral_sub h.first (integrable_const _),integral_const,h.mean,smul_eq_mul,sub_self]

def change (m : Measure S) (r : S → ℝ) (d : ℝ) :=
  ((∫ s, (r s+d)^2 ∂m) - ∫ s, r s^2 ∂m)/2

theorem work_one {r : S → ℝ} {j : ℝ} (h : Profile m r j) (d : ℝ) :
    change m r d = m.real Set.univ*(j*d+d^2/2) := by
  unfold change
  simp_rw [add_sq, mul_assoc]
  have hi : Integrable (fun s => r s^2 + 2*(r s*d)) m := h.second.add ((h.first.mul_const d).const_mul 2)
  rw [integral_add hi (integrable_const _),
    integral_add h.second ((h.first.mul_const d).const_mul 2),integral_const_mul,
    integral_mul_const,h.mean,integral_const,smul_eq_mul]
  ring

theorem signed {r₁ r₂ r₃ : S → ℝ} {j : Point}
    (h₁ : Profile m r₁ j.1) (h₂ : Profile m r₂ j.2.1) (h₃ : Profile m r₃ j.2.2) (d : Point) :
    change m r₁ d.1 + change m r₂ d.2.1 + change m r₃ d.2.2 =
      m.real Set.univ * (dot j d + dot d d/2) := by
  rw [work_one h₁,work_one h₂,work_one h₃]
  unfold dot
  ring

theorem means (L : ℝ) (j d : Point) :
    L*(dot j d + dot d d/2) = energy L (j+d) - energy L j := by
  simp [energy,dot]
  ring

theorem matched (L a : ℝ) {u v : Point} (hu : u.2.2 = 0) (hv : v.2.2 = 0) :
    let j := lift a u
    energy L (jump a j u v) - energy L j = L*a^2/3*(dot v v-dot u u) := by
  dsimp only
  have h := (mismatch a (lift a u) u v).1
  rw [sub_self,sub_eq_zero] at h
  have base := split hu L a 0
  have next := split hv L a 0
  rw [show common 0 = 0 from rfl,add_zero] at base next
  rw [h,base,next]
  ring

theorem signed_cost {L a : ℝ} (hL : 0 < L) (ha : a ≠ 0) :
    0 < energy L (launch a) ∧ energy L (launch a + -launch a) - energy L (launch a) < 0 := by
  have h : 0 < energy L (launch a) := by rw [(launch_cost a L).1]; positivity
  exact ⟨h,by simpa [energy,dot] using h⟩

def exchange (μ : ℝ) (w a b : Point) : Point × Point :=
  (μ • cross w b, (-μ) • cross w a)

def incoming (y : ℝ × ℝ) : Point :=
  (0, 2*(y.1+y.2)/Real.sqrt 7, Real.sqrt 3*(y.1-y.2)/Real.sqrt 7)

theorem interjump {μ : ℝ} (h : 0 < μ) :
    let a : Point := (0,0,1)
    let b : Point := (1,0,0)
    let w := incoming (1,1)
    let v := exchange μ w a b
    let dW := T (cross v.1 b + cross a v.2)
    w = (0,4/Real.sqrt 7,0) ∧ v = ((-4*μ/Real.sqrt 7) • a,(-4*μ/Real.sqrt 7) • b) ∧
      T (cross a b) = b ∧ dW = (-8*μ/Real.sqrt 7) • b ∧ dW ≠ 0 := by
  dsimp only
  have hn : μ ≠ 0 := h.ne'
  norm_num [exchange,incoming,cross,T,Prod.ext_iff,hn,Real.sqrt_ne_zero']
  ring_nf
  simp

end TriOctagon.Loops
