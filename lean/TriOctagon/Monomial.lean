module

public import TriOctagon.Graph
public import TriOctagon.Metrics

/-! SCC01. Only the native phase-off amplitude map is classified. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Monomial
open Native Matrix
open scoped ComplexConjugate
abbrev I₃ := ZMod 3
abbrev Mat := Matrix I₃ I₃ ℂ
variable {U : Mat} {e g : ℝ} {k : Wells 3}

def Symmetry (e g : ℝ) (k : Wells 3) (U : Mat) :=
  ∀ x, U *ᵥ step e g 0 k x = step e g 0 k (U *ᵥ x)

def cubic (x : State 3) : State 3 := fun i => x i * (‖x i‖ : ℂ)^2

theorem doubled (x : State 3) (e g : ℝ) (k : Wells 3) :
    pre e g k ((2 : ℂ) • x) =
    (2 : ℂ) • pre e g k x - (6 * (e : ℂ)) • cubic x := by
  funext i
  simp [pre,lap,cubic]
  ring

theorem cubic_symmetry (he : e ≠ 0) (hs : Symmetry e g k U) (x : State 3) :
    U *ᵥ cubic x = cubic (U *ᵥ x) := by
  simp only [Symmetry,step,sync_off] at hs
  have ht := hs ((2 : ℂ) • x)
  rw [mulVec_smul,doubled,doubled,mulVec_sub,mulVec_smul,mulVec_smul,hs] at ht
  exact (smul_right_injective _ (by exact_mod_cast
    (show (6:ℝ)*e ≠ 0 by positivity))) (sub_right_inj.mp ht)

theorem entry_norm (he : e ≠ 0) (hs : Symmetry e g k U) (i j : I₃) (h : U i j ≠ 0) :
    ‖U i j‖ = 1 := by
  have hb : cubic (Pi.single j 1) = Pi.single j 1 := by
    funext r
    by_cases hr : r = j <;> simp [cubic,hr]
  have hx := cubic_symmetry he hs (Pi.single j 1)
  rw [hb,mulVec_single] at hx
  have h1 : U i j = U i j * (‖U i j‖:ℂ)^2 := by
    simpa [cubic] using congrFun hx i
  have h2 : (1:ℂ) = (‖U i j‖:ℂ)^2 :=
    mul_left_cancel₀ h ((mul_one _).trans h1)
  have h3 : (1:ℝ) = ‖U i j‖^2 := by exact_mod_cast h2
  nlinarith [norm_nonneg (U i j)]

theorem row_norm (hu : U ∈ unitaryGroup I₃ ℂ) (i : I₃) :
    ∑ j, ‖U i j‖^2 = 1 := by
  have h := congrArg (fun M : Mat => M i i) (mem_unitaryGroup_iff.mp hu)
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply,star_eq_conjTranspose,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    using h

theorem monomial (hu : U ∈ unitaryGroup I₃ ℂ) (he : e ≠ 0) (hs : Symmetry e g k U) :
    ∃ (σ : Equiv.Perm I₃) (a : I₃ → ℂ), (∀ i, ‖a i‖ = 1) ∧
      ∀ x : State 3, ∀ i, (U *ᵥ x) i = a i * x (σ i) := by
  have exists_entry (i : I₃) : ∃ j, U i j ≠ 0 := by
    by_contra! h
    simpa [h] using row_norm hu i
  choose f hf using exists_entry
  have norm_f (i : I₃) := entry_norm he hs i _ (hf i)
  have unique (i j : I₃) (hj : j ≠ f i) : U i j = 0 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖U i k‖^2)
      (Finset.subset_univ ({j,f i} : Finset I₃)) (fun _ _ _ => sq_nonneg _)
    rw [row_norm hu,Finset.sum_pair hj,norm_f] at h
    exact norm_eq_zero.mp (by nlinarith)
  have surj : Function.Surjective f := by
    intro j
    by_contra hn
    have hz (i : I₃) : U i j = 0 := unique i j (fun h => hn ⟨i,h.symm⟩)
    have ht := congrArg (fun M : Mat => M j j) hu.1
    simp [Matrix.mul_apply,hz] at ht
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,
    fun i => U i (f i),norm_f,?_⟩
  intro x i
  change ∑ j, U i j*x j = U i (f i)*x (f i)
  exact Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _) (fun j _ hj => by
    rw [unique i j hj,zero_mul])

theorem total_basis (a : ℂ) (j : I₃) :
    Graph.total (a • (Pi.single j 1)) = a := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl <;> simp [Graph.total,
    show (2 : I₃) ≠ 0 by decide, show (2 : I₃) ≠ 1 by decide,
    show (0 : I₃) ≠ 2 by decide, show (1 : I₃) ≠ 2 by decide]

theorem coupled (hu : U ∈ unitaryGroup I₃ ℂ) (he : e ≠ 0) (hg : g ≠ 0)
    (hs : Symmetry e g k U) :
    ∃ (σ : Equiv.Perm I₃) (z : ℂ), ‖z‖ = 1 ∧ (∀ i, k (σ i) = k i) ∧
      ∀ x : State 3, ∀ i, (U *ᵥ x) i = z * x (σ i) := by
  obtain ⟨σ,a,ha,hr⟩ := monomial hu he hs
  simp only [Symmetry,step,sync_off] at hs
  have eqn (i j : I₃) := congrFun (hs (Pi.single (σ j) 1)) i
  have basic (i j : I₃) :
      a i * pre e g k (Pi.single (σ j) 1) (σ i) =
      pre e g k (a j • Pi.single j 1) i := by
    have hx : U *ᵥ Pi.single (σ j) 1 = a j • Pi.single j 1 := by
      funext r
      by_cases h : r = j <;> simp [hr,h]
    simpa only [hr,hx] using eqn i j
  have total1 (j : I₃) : Graph.total (Pi.single j 1) = 1 := by
    simpa using total_basis 1 j
  have same (i : I₃) : a i = a 0 := by
    by_cases hi : i = 0
    · rw [hi]
    have h := basic i 0
    simp [pre,Graph.lap_total,total1,total_basis,hi] at h
    exact mul_right_cancel₀ (show (g:ℂ) ≠ 0 by exact_mod_cast hg)
      (h.trans (mul_comm _ _))
  refine ⟨σ,a 0,ha _,?_,by simp [hr,same]⟩
  intro i
  have h := basic i i
  simp [pre,Graph.lap_total,total1,total_basis,ha] at h
  have hai : a i ≠ 0 := by intro hz; simpa [hz] using ha i
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show a i*(e:ℂ) ≠ 0 by exact mul_ne_zero hai (by exact_mod_cast he))
  linear_combination h

end TriOctagon.Monomial
