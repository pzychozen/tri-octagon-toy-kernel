module

public import TriOctagon.Work
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# GM02 work at fixed geometry and storage-dependent frozen advance

These are identities for the additional model. No existence of a solver
root is needed for residual accounting, or inferred from conservation.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Stores

abbrev V := Fin 3 → ℝ
def dot (x y : V) := x 0*y 0+x 1*y 1+x 2*y 2
abbrev Source := ℝ × V

def energy (G C r : ℝ) (n : V) (a b : Source) :=
  Work.gravity G r a.1 b.1 + C/r^3 * (dot a.2 b.2 - 3*dot n a.2*dot n b.2)

def field (G C r : ℝ) (n : V) (a : Source) : Source :=
  (-G/r*a.1, fun i => C/r^3 * (3*n i * dot n a.2 - a.2 i))

def mean (x y : Source) := ((1:ℝ)/2) • (x+y)

def charge (a b f : Source) := f.1*(b.1-a.1) - dot f.2 (b.2-a.2)

theorem simultaneous (G C r : ℝ) (n : V) (a b a' b' : Source) :
    energy G C r n a' b' - energy G C r n a b =
      charge a a' (mean (field G C r n b) (field G C r n b')) +
      charge b b' (mean (field G C r n a) (field G C r n a')) := by
  have h (x y z : Source) :
      charge x y (field G C r n z) = energy G C r n y z - energy G C r n x z := by
    simp only [charge,field,energy,Work.gravity,dot,Pi.sub_apply]
    ring
  have m (x y u v : Source) : charge x y (mean u v) = (charge x y u + charge x y v)/2 := by
    simp only [charge,mean,dot,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have sym (x y : Source) : energy G C r n y x = energy G C r n x y := by
    unfold energy Work.gravity dot
    ring
  rw [m,m,h,h,h,h,sym a b',sym a b,sym a' b',sym a' b]
  ring

def residual (η S h s L : ℝ) := s-h+η*L/(2*S)
def store (S h : ℝ) := S*h^2/2
def nextStore (h s : ℝ) := 2*s-h
def total (η S T U h k : ℝ) := η*U + store S h + store T k

theorem store_nonnegative {S : ℝ} (hS : 0 < S) (h : ℝ) : 0 ≤ store S h := by
  unfold store
  positivity

theorem feedback_iff {S : ℝ} (hS : 0 < S) (η h s L : ℝ) :
    residual η S h s L = 0 ↔
      nextStore h s = h-η/S*L ∧ s = (h+nextStore h s)/2 := by
  unfold residual nextStore
  constructor
  · intro he
    refine ⟨?_,by ring⟩
    field_simp at he ⊢
    linarith
  · rintro ⟨he,_⟩
    field_simp at he ⊢
    linarith

theorem store_defect {S : ℝ} (hS : 0 < S) (η h s L : ℝ) :
    store S (nextStore h s) - store S h + η*s*L = 2*S*s*residual η S h s L := by
  unfold store nextStore residual
  field_simp
  ring

section Paths
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Frozen directions d and e are evaluated at the initial state only. -/
def advance (x y : E) (s : ℝ) := x + s • (y-x)

theorem neutral {S : ℝ} (hS : 0 < S) (x y : E) (L : ℝ) :
    residual 0 S 1 1 L = 0 ∧ nextStore 1 1 = 1 ∧ advance x y 1 = y ∧
    ∀ s, residual 0 S 1 s L = 0 → s = 1 := by
  refine ⟨(feedback_iff hS 0 1 1 L).mpr ?_,?_,?_,?_⟩ <;>
    norm_num [residual,nextStore,advance,sub_eq_zero]

theorem nonneutral (S h s L : ℝ) :
    residual 0 S h s L = 0 ↔ s = h := by simp [residual,sub_eq_zero]

theorem immobile (x : E) (s : ℝ) : advance x x s = x := by simp [advance]

def segment (q : E) (s t : ℝ) (d e : E) (u : ℝ) :=
  q + u • (s • d + t • e)

def line (J : ℝ → (E →L[ℝ] ℝ)) (d : E) := ∫ u in (0:ℝ)..1, J u d

theorem zero_direction (J : ℝ → (E →L[ℝ] ℝ)) : line J 0 = 0 := by simp [line]

variable (U : E → ℝ) (J : ℝ → (E →L[ℝ] ℝ)) (q d e : E) (s t : ℝ)

theorem path_work (hc : Continuous J)
    (hj : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasFDerivAt U (J u) (segment q s t d e u)) :
    U (q + (s • d + t • e)) - U q = s * line J d + t * line J e := by
  have hd : Continuous (fun u => J u d) := hc.clm_apply continuous_const
  have he : Continuous (fun u => J u e) := hc.clm_apply continuous_const
  have hd' := (continuous_const.mul hd : Continuous (fun u => s * J u d)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  have he' := (continuous_const.mul he : Continuous (fun u => t * J u e)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  change IntervalIntegrable (fun u => s * J u d) MeasureTheory.volume 0 1 at hd'
  change IntervalIntegrable (fun u => t * J u e) MeasureTheory.volume 0 1 at he'
  have h : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (U ∘ segment q s t d e)
      (s * J u d + t * J u e) u := by
    intro u hu
    have hseg : HasDerivAt (segment q s t d e) (s • d + t • e) u := by
      have hseg' := (hasDerivAt_const u q).add ((hasDerivAt_id' u).smul_const (s • d + t • e))
      rw [zero_add,one_smul] at hseg'
      exact hseg'
    simpa only [map_add,map_smul,smul_eq_mul] using (hj u hu).comp_hasDerivAt u hseg
  have fact := intervalIntegral.integral_eq_sub_of_hasDerivAt h (hd'.add he')
  rw [intervalIntegral.integral_add hd' he',intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at fact
  simpa [segment,line] using fact.symm

theorem energy_defect {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (η h k : ℝ)
    (hc : Continuous J)
    (hj : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasFDerivAt U (J u) (segment q s t d e u)) :
    total η S T (U (q + (s • d + t • e))) (nextStore h s) (nextStore k t) -
      total η S T (U q) h k =
    2*(S*s*residual η S h s (line J d) + T*t*residual η T k t (line J e)) := by
  unfold total
  linear_combination η * path_work U J q d e s t hc hj +
    store_defect hS η h s (line J d) + store_defect hT η k t (line J e)

theorem conservation {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (η h k : ℝ)
    (hc : Continuous J)
    (hj : ∀ u ∈ Set.uIcc (0:ℝ) 1, HasFDerivAt U (J u) (segment q s t d e u))
    (hs : residual η S h s (line J d) = 0) (ht : residual η T k t (line J e) = 0) :
    total η S T (U (q + (s • d + t • e))) (nextStore h s) (nextStore k t) =
      total η S T (U q) h k := by
  rw [← sub_eq_zero,energy_defect U J q d e s t hS hT η h k hc hj,hs,ht]
  ring

end Paths

def selfEnergy (G J μ K : ℝ) (a : Source) :=
  -G*J/2 * a.1^2 - μ*K/3 * dot a.2 a.2

theorem self_change (G J μ K : ℝ) (a b : Source) :
    selfEnergy G J μ K b - selfEnergy G J μ K a =
      -G*J/2 * (b.1+a.1)*(b.1-a.1) - μ*K/3 * dot (b.2+a.2) (b.2-a.2) := by
  simp only [selfEnergy,dot,Pi.add_apply,Pi.sub_apply]
  ring

theorem kinetic_change {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (p : V) :
    dot p p/(2*n) - dot p p/(2*m) = -dot p p*(n-m)/(2*m*n) := by
  field_simp
  ring

theorem extra_account {E E' A A' : ℝ} (he : E' = E) :
    E'+A' = E+A ↔ A' = A := by rw [he,add_right_inj]

end TriOctagon.Stores
