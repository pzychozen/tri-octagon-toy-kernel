module

public import TriOctagon.Capacity

/-! Native first, then the exact exchange flow. Conservation, free transport
and continuity of that flow are separate input hypotheses. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Cadence
open Capacity Native Filter
open scoped Topology

variable {A B : Type*}

def roundStep (F : A → A) (flow : A × B → A × B) (x : A × B) := flow (F x.1,x.2)
def total (n : A → ℝ) (e : B → ℝ) (x : A × B) := n x.1 + e x.2
def base (F : A → A) (n : A → ℝ) (x : A × B) := n (F x.1) - n x.1

theorem one (F : A → A) (n : A → ℝ) (e : B → ℝ) {flow : A × B → A × B}
    (hc : ∀ y, total n e (flow y) = total n e y) (x : A × B) :
    total n e (roundStep F flow x) - total n e x = base F n x := by
  rw [roundStep,hc]
  simp [total,base]

theorem telescope (F : A → A) (n : A → ℝ) (e : B → ℝ) {flow : A × B → A × B}
    (hc : ∀ y, total n e (flow y) = total n e y) (x : ℕ → A × B)
    (hx : ∀ i, x (i+1) = roundStep F flow (x i)) (k N : ℕ) :
    total n e (x (k+N)) - total n e (x k) =
      ∑ i ∈ Finset.range N, base F n (x (k+i)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,← ih,← Nat.add_assoc,hx (k+m),← one F n e hc]
    ring

theorem recovery {a b B₀ na nb : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : nb+b-(na+a) = B₀) :
    (nb-na-B₀)/a = 1-b/a ∧ (nb-na-B₀)/a ≤ 1 ∧
      (0 ≤ (nb-na-B₀)/a ↔ b ≤ a) ∧ (nb-na)/a = (nb-na-B₀)/a+B₀/a := by
  have hh : nb-na-B₀ = a-b := by linarith
  rw [hh,sub_div,div_self ha.ne']
  exact ⟨rfl,sub_le_self _ (div_nonneg hb ha.le),by
    rw [sub_nonneg,div_le_iff₀ ha,one_mul],by field_simp; linarith⟩

theorem decoupled (F : A → A) {P : Type*} (free : ℝ → B → B)
    (ha : ∀ t s y, free (t+s) y = free t (free s y)) (hz : ∀ y, free 0 y = y)
    (d : ℝ) (x : A × B × P) (k : ℕ) :
    (roundStep F (fun y : A × B × P => (y.1, free d y.2.1, y.2.2)))^[k] x =
    (F^[k] x.1, free (k*d) x.2.1, x.2.2) := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Nat.cast_succ,
      add_mul,one_mul,add_comm,ha]
    rfl

/-- A core satisfying the zero-coupling equations stays fixed. -/
theorem still {x : ℝ → Vec} (h : Exchange x (fun _ => 0) (fun _ => 0)) (s t : ℝ) :
    x s = x t := by
  have hc {f : ℝ → ℂ} (d : ∀ r, HasDerivAt f 0 r) : f s = f t :=
    is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt) (fun r => (d r).deriv) s t
  exact Prod.ext (hc (by simpa using h.a : ∀ r, HasDerivAt (fun k => (x k).1) 0 r))
    (Prod.ext (hc (by simpa using h.b : ∀ r, HasDerivAt (fun k => (x k).2.1) 0 r))
      (hc (by simpa using h.c : ∀ r, HasDerivAt (fun k => (x k).2.2) 0 r)))

def lower (α : ℝ) (x : Vec) := α/2 * max ‖Z x‖ (J x)
def budget (α : ℝ) (x : Vec) := α/2*stock x - lower α x

theorem moving (α : ℝ) (x y : Vec) :
    budget α y - budget α x = α/2*(stock y-stock x)-(lower α y-lower α x) := by
  unfold budget
  ring

theorem indexed {x : ℝ → Vec} {u v : ℝ → ℝ} (h : Exchange x u v) (s t : ℝ)
    {E : ℝ → ℝ} {B₀ H α : ℝ} (ha : 0 < α)
    (bal : α/2*stock (x t)+E t = H+B₀) :
    E t ≤ H+B₀-lower α (x s) := by
  rw [lower,bilinear h s t,projection h s t,← bal]
  linarith [mul_le_mul_of_nonneg_left (floor_bound (x t)).1 (show 0 ≤ α/2 by positivity)]

def coords (x : State 3) : Vec := (x 1,x 2,x 0)

/-- At yaw zero, cycle channels so that the kernel axis E₁ is last.
The floor varies even when no capacity is created. -/
theorem witness (g l : ℝ) :
    let x : State 3 := fun _ => 1
    let y := step 1 g l (fun _ => 2) x
    lower 2 (coords x) = 3 ∧ lower 2 (coords y) = 12 ∧
    budget 2 (coords x) = 0 ∧ budget 2 (coords y) = 0 := by
  have hs : step 1 g l (fun _ => 2) (fun _ => 1 : State 3) = fun _ => 2 := by
    funext i
    norm_num [step,sync,turn,kick,pair,pre,lap]
  dsimp only
  rw [hs]
  norm_num [budget,lower,coords,Z,J,h,stock,Complex.norm_ofNat]

theorem small {X : Type*} [NormedAddCommGroup X] (F : X → X) (flow : ℝ → X → X)
    (x : X) (hc : ContinuousWithinAt (fun d => flow d (F x)) (Set.Ici 0) 0)
    (hz : flow 0 (F x) = F x) (hne : F x ≠ x) :
    Tendsto (fun d => flow d (F x)) (𝓝[>] 0) (𝓝 (F x)) ∧
    Tendsto (fun d => ‖flow d (F x)-x‖) (𝓝[>] 0) (𝓝 ‖F x-x‖) ∧
    0 < ‖F x-x‖ ∧ Tendsto (fun d => ‖flow d (F x)-x‖/d) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun d => flow d (F x)) (𝓝[>] 0) (𝓝 (F x)) := by
    simpa only [hz] using (hc.mono Set.Ioi_subset_Ici_self).tendsto
  have hd := (ht.sub (tendsto_const_nhds (x := x))).norm
  have hp : 0 < ‖F x-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  refine ⟨ht,hd,hp,?_⟩
  simp_rw [div_eq_mul_inv]
  exact hd.pos_mul_atTop hp tendsto_inv_nhdsGT_zero

end TriOctagon.Cadence
