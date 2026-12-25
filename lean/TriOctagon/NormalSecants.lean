module

public import TriOctagon.NormalForms
public import TriOctagon.Graph

/-! Exact secants of the native potential and its simultaneous prestage. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NormalForms
open Native Matrix

variable (p : Profile)

def re (w : Tri) : Vec := fun i => (w i).re
def im (w : Tri) : Vec := fun i => (w i).im
def base : Tri := fun i => (p.r i : ℂ)
def point (t : ℝ) (w : Tri) : Tri := base p + t • w
def stage := Native.pre p.ε p.g p.k
def update := Native.step p.ε p.g p.l p.k

def graphSq (x : Tri) := NPC.edge x 0 1 + NPC.edge x 0 2 + NPC.edge x 1 2
def well (k : ℝ) (z : ℂ) := (‖z‖^2)^2/4-k*‖z‖^2/2
def potential (x : Tri) := p.ε*(∑ i, well (p.k i) (x i)) + p.g/2*graphSq x

theorem specialized (hε : p.ε = 1/10) (hg : p.g = 1/60) (hk : p.k = Bearings.phaseWells)
    (x : Tri) : potential p x = NPC.potential x := by
  unfold potential NPC.potential NPC.energy NPC.intensities well graphSq
  rw [hε,hg,hk]
  norm_num

def gap (t : ℝ) (w : Tri) :=
  form (block p 1) (re w) + form (block p 0) (im w) +
    ∑ i, p.ε*t*‖w i‖^2*(2*p.r i*(w i).re + t/2*‖w i‖^2)

theorem gap_zero (w : Tri) :
    gap p 0 w = form (block p 1) (re w) + form (block p 0) (im w) := by simp [gap]

theorem continuous_gap : Continuous (fun y : ℝ × Tri => gap p y.1 y.2) := by
  simp only [gap,form,dotProduct,Pi.sub_apply,act,re,im]
  fun_prop

theorem point_apply (t : ℝ) (w : Tri) (i : Site) :
    point p t w i = (p.r i : ℂ) + (t : ℂ) * w i := by
  simp [point,base,Complex.real_smul]

theorem graph_secant (t : ℝ) (w : Tri) :
    graphSq (point p t w) - graphSq (base p) =
      ∑ i, (-2*t*((∑ j, p.r j) - 3*p.r i)*re w i -
        t^2*(re w i*((∑ j, re w j) - 3*re w i) + im w i*((∑ j, im w j) - 3*im w i))) := by
  simp only [graphSq,NPC.edge,sum3,point_apply,base,re,im,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

set_option maxHeartbeats 900000 in
theorem site_secant (t : ℝ) (w : Tri) (i : Site) :
    2*p.ε*(well (p.k i) (point p t w i) - well (p.k i) (base p i)) +
    p.g*(-2*t*((∑ j, p.r j) - 3*p.r i)*re w i -
      t^2*(re w i*((∑ j, re w j) - 3*re w i) + im w i*((∑ j, im w j) - 3*im w i))) =
    t^2*(re w i * (re w i - (block p 1 *ᵥ re w) i) +
      im w i * (im w i - (block p 0 *ᵥ im w) i) +
      p.ε*t*‖w i‖^2*(2*p.r i*(w i).re + t/2*‖w i‖^2)) := by
  simp only [act,diag,well,point_apply,base,re,im,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (-2*t*(w i).re) * p.fixed i

/-- Exact polynomial identity, including the cubic and quartic remainders. -/
theorem potential_secant (t : ℝ) (w : Tri) :
    2*(potential p (point p t w) - potential p (base p)) = t^2*gap p t w := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => site_secant p t w i
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] at he
  have hg := graph_secant p t w
  rw [potential,potential,gap,form,form,dotProduct,dotProduct]
  simp only [Pi.sub_apply]
  rw [show graphSq (point p t w) = _ from sub_eq_iff_eq_add.mp hg]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [he]

/-- Direction after the prestage, including terms of positive degree in t. -/
def first (t : ℝ) (w : Tri) : Tri := fun i =>
  (⟨(block p 1 *ᵥ re w) i, (block p 0 *ᵥ im w) i⟩ : ℂ) -
  ((p.ε*t:ℝ):ℂ) * (((2*p.r i*(w i).re:ℝ):ℂ)*w i + (‖w i‖:ℂ)^2*point p t w i)

theorem first_zero (w : Tri) (i : Site) :
    first p 0 w i = ⟨(block p 1 *ᵥ re w) i,(block p 0 *ᵥ im w) i⟩ := by simp [first]

theorem continuous_point : Continuous (fun y : ℝ × Tri => point p y.1 y.2) := by
  unfold point
  fun_prop

theorem continuous_first : Continuous (fun y : ℝ × Tri => first p y.1 y.2) := by
  rw [continuous_pi_iff]
  intro i
  have pair (a b : ℝ) : (⟨a,b⟩:ℂ) = (a:ℂ) + (b:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  simp only [first,act,re,im,point_apply,pair]
  fun_prop

set_option maxHeartbeats 950000 in
theorem pre_secant (t : ℝ) (w : Tri) :
    stage p (point p t w) = point p t (first p t w) := by
  funext i
  have hf := p.fixed i
  rw [sum3] at hf
  rw [stage,Native.pre,Graph.lap_total,Graph.total]
  simp only [first,act,diag,sum3,re,im,point_apply,← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  apply Complex.ext
  · simp
    linear_combination hf
  · simp
    ring

theorem stage_base : stage p (base p) = base p := by
  simpa [point] using pre_secant p 0 0

end TriOctagon.NormalForms
