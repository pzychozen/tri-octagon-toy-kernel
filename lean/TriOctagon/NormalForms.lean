module

public import TriOctagon.NPC
public import Mathlib.Analysis.Matrix.Spectrum

/-! NPC §3. Cartesian form of the two Hessian blocks and the normal multipliers. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NormalForms
open Native Matrix

abbrev Site := ZMod 3
abbrev Vec := Wells 3
abbrev Tri := State 3
abbrev Mat := Matrix Site Site ℝ

structure Profile where
  ε : ℝ
  g : ℝ
  l : ℝ
  k : Vec
  r : Vec
  pos : ∀ i, 0 < r i
  coupling : 0 < g
  fixed : ∀ i, ε * r i * (k i - r i ^ 2) + g * ((∑ j, r j) - 3*r i) = 0

variable (p : Profile)

theorem sum3 {R : Type*} [AddCommMonoid R] (f : Site → R) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset Site) = {0,1,2} := by decide
  rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
    add_assoc]

/-- d=1 selects the radial derivative A, d=0 the imaginary prestage derivative H. -/
def diag (d : ℝ) (i : Site) := 1 + p.ε * (p.k i - (1+2*d)*p.r i^2) - 3*p.g
def block (d : ℝ) : Mat :=
  Matrix.of fun i j => (if i = j then diag p d i else 0) + p.g

theorem symmetric (d : ℝ) : (block p d).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [block,h,Ne.symm h]

theorem act (d : ℝ) (x : Vec) (i : Site) :
    (block p d *ᵥ x) i = diag p d i * x i + p.g * ∑ j, x j := by
  simp [block,Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]

theorem stationary : block p 0 *ᵥ p.r = p.r := by
  funext i
  rw [act,diag]
  linear_combination p.fixed i

theorem diagonal_balance (i : Site) :
    (1-diag p 0 i)*p.r i = p.g * ∑ j, p.r j := by
  have h := congrFun (stationary p) i
  rw [act] at h
  linarith

def d : ℝ := 1-9*p.l

/-- The common phase is removed only from the phase stability test. -/
def Stable : Prop :=
  (∀ i, |(symmetric p 1).eigenvalues i| < 1) ∧
  (∀ i, (symmetric p 0).eigenvalues i ≠ 1 →
    |d p * (symmetric p 0).eigenvalues i| < 1)

def form (M : Mat) (x : Vec) := x ⬝ᵥ (x - M *ᵥ x)

variable {M : Mat}

theorem selfadjoint (h : M.IsHermitian) (x y : Vec) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,← vecMul_transpose,show Mᵀ = M from Matrix.isHermitian_iff_isSymm.mp h]

def coord (h : M.IsHermitian) (x : Vec) (i : Site) :=
  x ⬝ᵥ (h.eigenvectorBasis i).ofLp

theorem parseval (h : M.IsHermitian) (x y : Vec) :
    x ⬝ᵥ y = ∑ i, coord h x i * coord h y i := by
  have he := h.eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp [EuclideanSpace.inner_eq_star_dotProduct] at he
  rw [dotProduct_comm]
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm _ x]; rfl

theorem coord_act (h : M.IsHermitian) (x : Vec) (i : Site) :
    coord h (M *ᵥ x) i = h.eigenvalues i * coord h x i := by
  rw [coord,← selfadjoint h,h.mulVec_eigenvectorBasis,dotProduct_smul]
  rfl

theorem some_coord (h : M.IsHermitian) {x : Vec} (hx : x ≠ 0) :
    ∃ i, coord h x i ≠ 0 := by
  have hn := mt dotProduct_self_eq_zero.mp hx
  rw [parseval h] at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨i,left_ne_zero_of_mul hi⟩

theorem energy_modes (h : M.IsHermitian) (x : Vec) :
    form M x = ∑ i, (1-h.eigenvalues i) * coord h x i ^ 2 := by
  rw [form,parseval h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show coord h (x-M *ᵥ x) i = coord h x i - coord h (M *ᵥ x) i from
    sub_dotProduct _ _ _,coord_act]
  ring

theorem spectral_drop (h : M.IsHermitian) (s : ℝ) (x : Vec)
    (hs : ∀ i, h.eigenvalues i ≠ 1 → h.eigenvalues i < 1 ∧ |s*h.eigenvalues i| < 1)
    (hn : ∃ i, h.eigenvalues i ≠ 1 ∧ coord h x i ≠ 0) :
    form M (s • (M *ᵥ x)) < form M x := by
  rw [energy_modes h,energy_modes h]
  have drop (i : Site) (hi : h.eigenvalues i ≠ 1) (hx : coord h x i ≠ 0) :
      (1-h.eigenvalues i) * coord h (s • (M *ᵥ x)) i ^ 2 <
      (1-h.eigenvalues i) * coord h x i ^ 2 := by
    obtain ⟨h₁,h₂⟩ := hs i hi
    have hc : coord h (s • (M *ᵥ x)) i = (s*h.eigenvalues i)*coord h x i := by
      rw [mul_assoc,← coord_act,coord,smul_dotProduct]
      rfl
    rw [hc,mul_pow]
    apply mul_lt_mul_of_pos_left _ (sub_pos.mpr h₁)
    exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hx) ((sq_lt_one_iff_abs_lt_one _).mpr h₂)
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : h.eigenvalues i = 1
    · simp [hi]
    by_cases hx : coord h x i = 0
    · rw [show coord h (s • (M *ᵥ x)) i = s * coord h (M *ᵥ x) i from
        smul_dotProduct _ _ _,coord_act,hx]
      simp
    exact (drop i hi hx).le
  · obtain ⟨i,hi,hx⟩ := hn
    exact ⟨i,Finset.mem_univ _,drop i hi hx⟩

theorem phase_bound {v : Vec} (hv : v ≠ 0) {a : ℝ}
    (he : block p 0 *ᵥ v = a • v) : a ≤ 1 := by
  by_contra! ha
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => |v j| / p.r j) Finset.univ_nonempty
  have bound (j : Site) : |v j| * p.r i ≤ |v i| * p.r j :=
    (div_le_div_iff₀ (p.pos j) (p.pos i)).mp (hi j (Finset.mem_univ _))
  have hn : v i ≠ 0 := by
    intro hz
    apply hv
    funext j
    have hb := bound j
    rw [hz,abs_zero,zero_mul] at hb
    exact abs_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_left hb (p.pos i)) (abs_nonneg _))
  have hc : |∑ j, v j| * p.r i ≤ |v i| * ∑ j, p.r j := by
    apply (mul_le_mul_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (p.pos i).le).trans
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => bound j
  have ht := congrFun he i
  rw [act,Pi.smul_apply,smul_eq_mul] at ht
  have hb : (a-diag p 0 i)*|v i| ≤ p.g * |∑ j, v j| := by
    calc
      _ ≤ |a-diag p 0 i| * |v i| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = _ := by
        rw [← abs_mul,show (a-diag p 0 i)*v i = p.g * ∑ j, v j by linarith,
          abs_mul,abs_of_pos p.coupling]
  have hb' : (a-diag p 0 i)*|v i| * p.r i ≤ p.g * (|v i| * ∑ j, p.r j) :=
    (mul_le_mul_of_nonneg_right hb (p.pos i).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc p.coupling.le)
  have hs := mul_pos (mul_pos (sub_pos.mpr ha) (abs_pos.mpr hn)) (p.pos i)
  have hdiag := congrArg (fun t => t * |v i|) (diagonal_balance p i)
  linarith only [hb',hs,hdiag]

theorem phase_kernel {v : Vec} (hz : v 0 = 0) (he : block p 0 *ᵥ v = v) : v = 0 := by
  have h := congrFun he 0
  rw [act,hz,mul_zero,zero_add] at h
  have ht : 0 < p.g * ∑ j, p.r j := mul_pos p.coupling
    (Finset.sum_pos (fun i _ => p.pos i) Finset.univ_nonempty)
  funext i
  have hi := congrFun he i
  rw [act,h,add_zero] at hi
  have hd : 0 < (1-diag p 0 i)*p.r i := (diagonal_balance p i).symm ▸ ht
  exact (mul_eq_zero.mp (show (1-diag p 0 i)*v i = 0 by linarith)).resolve_left
    (left_ne_zero_of_mul hd.ne')

theorem radial_drop (h : Stable p) {v : Vec} (hv : v ≠ 0) :
    form (block p 1) (block p 1 *ᵥ v) < form (block p 1) v := by
  obtain ⟨i,hi⟩ := some_coord (symmetric p 1) hv
  have hlt (j) := (abs_lt.mp (h.1 j)).2
  simpa only [one_smul] using spectral_drop (symmetric p 1) 1 v
    (fun j _ => ⟨hlt j,by rw [one_mul]; exact h.1 j⟩) ⟨i,(hlt i).ne,hi⟩

theorem phase_drop (h : Stable p) {v : Vec} (hv : v ≠ 0) (hz : v 0 = 0) :
    form (block p 0) (d p • (block p 0 *ᵥ v)) < form (block p 0) v := by
  have hn : block p 0 *ᵥ v - v ≠ 0 := fun he => hv (phase_kernel p hz (sub_eq_zero.mp he))
  obtain ⟨i,hi⟩ := some_coord (symmetric p 0) hn
  apply spectral_drop (symmetric p 0)
  · intro j hj
    have hnz : ((symmetric p 0).eigenvectorBasis j).ofLp ≠ 0 := by
      intro he
      exact (symmetric p 0).eigenvectorBasis.orthonormal.ne_zero j
        (by ext k; exact congrFun he k)
    exact ⟨lt_of_le_of_ne (phase_bound p hnz
      ((symmetric p 0).mulVec_eigenvectorBasis j)) hj,h.2 j hj⟩
  · rw [show coord (symmetric p 0) (block p 0 *ᵥ v - v) i =
        coord (symmetric p 0) (block p 0 *ᵥ v) i - coord (symmetric p 0) v i from
        sub_dotProduct _ _ _, coord_act] at hi
    exact ⟨i,fun he => hi (by rw [he,one_mul,sub_self]),fun he => hi (by rw [he,mul_zero,sub_self])⟩

theorem phase_shift (b : ℝ) (x : Vec) : form (block p 0) (x + b • p.r) = form (block p 0) x := by
  rw [form,form,mulVec_add,mulVec_smul,stationary,add_sub_add_right_eq_sub,add_dotProduct,
    smul_dotProduct,dotProduct_sub p.r,selfadjoint (symmetric p 0) p.r,stationary]
  simp

end TriOctagon.NormalForms
