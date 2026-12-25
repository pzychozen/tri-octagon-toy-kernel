module

public import TriOctagon.ScreenedTriad

/-! GM01's inherited NRG metric on the positive triad. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ScreenedTriad
open Filter Topology

def radii (k : ℝ) (y : V) : V := fun i => √k + y i
def wells (k η : ℝ) (κ : V) : V := fun i => k + η*κ i
def H (ε g : ℝ) (k r b : V) : V := fun i =>
  b i + ε * (k i - r i ^ 2)*b i + g*(total b-3*b i)
def P (g : ℝ) (r f : V) : V := fun i =>
  f i + g / r i * (total (fun j => r j*f j) - total r * f i)
def weighted (r f h : V) := total (fun i => r i ^ 2 * f i * h i)

variable {ε k g η : ℝ} {κ y r : V}

theorem equation (hk : 0 < k) (ε g η : ℝ) (κ y : V) (i : Site) :
    H ε g (wells k η κ) (radii k y) (radii k y) i =
      radii k y i + fixed ε k g κ η y i := by
  unfold H wells radii fixed total
  linear_combination -ε*(√k + y i)*(Real.sq_sqrt hk.le)

theorem native_pre (ε g : ℝ) (k r : V) (i : Site) :
    Native.pre ε g k (fun j => (r j : ℂ)) i = (H ε g k r r i : ℂ) := by
  rw [Native.pre,Graph.lap_total]
  simp only [Graph.total,← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply,
    Complex.ofReal_re,Complex.ofReal_im,H,total]
  push_cast
  ring

theorem native_fixed {k : V} (hr : ∀ i, 0 < r i) (he : H ε g k r r = r) (l : ℝ) :
    Native.step ε g l k (fun j => (r j : ℂ)) = (fun j => (r j : ℂ)) := by
  have h : Native.pre ε g k (fun j => (r j : ℂ)) = (fun j => (r j : ℂ)) := by
    funext i
    rw [native_pre,he]
  have ha (j : Site) : (r j : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (hr j).le
  funext i
  simp [Native.step,h,Native.sync,Native.kick,Native.pair,ha]

theorem native_branch (hε : 0 < ε) (hk : 0 < k) (hd : 0 < 2*ε*k+3*g)
    (hκ : total κ = 0) :
    ∃ y : ℝ → V, D1.Germ (fixed ε k g κ) 0 y ∧
      HasDerivAt y (response ε k g κ) 0 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), ∀ l : ℝ, Native.step ε g l (wells k η κ)
        (fun j => (radii k (y η) j : ℂ)) = (fun j => (radii k (y η) j : ℂ)) := by
  obtain ⟨y,hy,hs,hp⟩ := analytic_branch hε hk hd hκ
  refine ⟨y,hy,hs,?_⟩
  filter_upwards [hp,hy.2.2.2] with η hη he
  apply native_fixed (r:=radii k (y η)) hη
  funext i
  rw [equation hk,he,Pi.zero_apply,add_zero]

theorem conjugacy {k : V} (hr : ∀ i, 0 < r i) (he : H ε g k r r = r) (f : V) (i : Site) :
    r i * P g r f i = H ε g k r (fun j => r j * f j) i := by
  have hp := congrFun he i
  have hn := (hr i).ne'
  rw [P,mul_add,← mul_assoc, mul_div_cancel₀ _ hn]
  simp only [H] at hp ⊢
  linear_combination -f i*hp

theorem preserves_axis (g : ℝ) (r : V) : P g r (fun _ => 1) = fun _ => 1 := by
  funext i
  simp [P]

theorem positive (hr : ∀ i, 0 < r i) {f : V} (hf : f ≠ 0) : 0 < weighted r f f := by
  have h (i : Site) : 0 ≤ r i ^ 2 * f i * f i := by rw [mul_assoc,← sq]; positivity
  unfold weighted total
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have hp : 0 < r i^2*f i*f i := by
    rw [mul_assoc,← sq]
    exact mul_pos (pow_pos (hr i) 2) (sq_pos_of_ne_zero hi)
  rcases (by decide : ∀ i : Site, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
    linarith only [hp,h 0,h 1,h 2]

theorem form (hr : ∀ i, 0 < r i) (g : ℝ) (f h : V) :
    weighted r f (h - P g r h) = g*(
      r 0*r 1*(f 0-f 1)*(h 0-h 1) +
      r 1*r 2*(f 1-f 2)*(h 1-h 2) +
      r 2*r 0*(f 2-f 0)*(h 2-h 0)) := by
  have hs (i : Site) :
      r i^2*f i*(h i - P g r h i) =
      g*r i*f i*(total r * h i - total (fun j => r j*h j)) := by
    have hp := hr i
    unfold P
    field_simp
    ring
  simp only [weighted,total,Pi.sub_apply,hs]
  ring

theorem self_adjoint (hr : ∀ i, 0 < r i) (g : ℝ) (f h : V) :
    weighted r f (P g r h) = weighted r (P g r f) h := by
  have h₁ := form hr g f h
  have h₂ := form hr g h f
  simp only [weighted,total,Pi.sub_apply] at h₁ h₂ ⊢
  linear_combination -h₁ + h₂

theorem unique_weights (hr : ∀ i, 0 < r i) (hg : g ≠ 0) (w : V) (hw : ∀ i, 0 < w i) :
    (∀ i j, w i * (g * r j/r i) = w j * (g * r i/r j)) ↔
    ∃ L : ℝ, 0 < L ∧ ∀ i, w i = L * r i^2 := by
  constructor
  · intro he
    refine ⟨w 0/r 0^2, div_pos (hw 0) (pow_pos (hr 0) 2),fun i => ?_⟩
    have hi := he i 0
    have h0 := hr 0
    have hp := hr i
    field_simp at hi ⊢
    exact hi
  · rintro ⟨L,_,h⟩ i j
    have hi := hr i
    have hj := hr j
    rw [h,h]
    field_simp

end TriOctagon.ScreenedTriad
