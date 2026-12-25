module

public import TriOctagon.Helicity
public import TriOctagon.Spectrum
public import TriOctagon.MeasureRay

/-! Derive the Fourier shifts of the fixed six-state product. All four
operators here use the adopted matrix forms in the helicity-major basis. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Product
open scoped ComplexConjugate Real

def root := (Complex.exp (2*π*Complex.I/3))⁻¹

theorem primitive : IsPrimitiveRoot root 3 := by
  simpa [root] using (Complex.isPrimitiveRoot_exp 3 (by decide)).inv

theorem root_sum : 1+root+root^2 = 0 := by
  simpa [Finset.sum_range_succ] using primitive.geom_sum_eq_zero (by decide)

def coords (x y z : ℂ) : C3 := fun i => if i = 0 then x else if i = 1 then y else z
def wave₀ := coords 1 1 1
def wave₁ := coords 1 root (root^2)
def wave₂ := coords 1 (root^2) root
def f0 : C3 := (Real.sqrt 3 : ℂ)⁻¹ • wave₀

def core (s t : ℂ) : C3 →ₗ[ℂ] C3 where
  toFun x i := s*x i + (t-s)*((x 0+x 1+x 2)/3)
  map_add' x y := by funext i; simp; ring
  map_smul' c x := by funext i; simp; ring

def shift : C3 →ₗ[ℂ] C3 where
  toFun x i := wave₁ i*x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp; ring

def channel (q r c : ℂ) := (core q r).comp (shift.comp (core c 1))

theorem core_actions (s t : ℂ) :
    core s t wave₀ = t • wave₀ ∧ core s t wave₁ = s • wave₁ ∧
    core s t wave₂ = s • wave₂ := by
  refine ⟨?_,?_,?_⟩ <;> funext i
  · simp [core,wave₀,coords]; ring
  · simp [core,wave₁,coords,root_sum]
  · have hr : 1+root^2+root = 0 := by linear_combination root_sum
    simp [core,wave₂,coords,hr]

theorem shift_actions :
    shift wave₀ = wave₁ ∧ shift wave₁ = wave₂ ∧ shift wave₂ = wave₀ := by
  have hr : root^2 * root^2 = root := by linear_combination root*primitive.pow_eq_one
  have hs : root * root^2 = 1 := by linear_combination primitive.pow_eq_one
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [shift,wave₀,wave₁,wave₂,coords,hr,hs,mul_comm (root^2) root,← sq]

theorem cycle (q r c : ℂ) : FourierCycle (channel q r c) q r c wave₀ wave₁ wave₂ := by
  obtain ⟨e,f,h⟩ := shift_actions
  obtain ⟨a,b,d⟩ := core_actions c 1
  obtain ⟨u,v,w⟩ := core_actions q r
  constructor <;> simp only [channel,LinearMap.comp_apply,a,b,d,one_smul,map_smul,e,f,h,
    u,v,w,smul_smul] <;> rw [mul_comm c]

theorem normalized_cycle (q r c : ℂ) :
    FourierCycle (channel q r c) q r c f0 (shift f0) (shift (shift f0)) := by
  obtain ⟨a,b,d⟩ := cycle q r c
  obtain ⟨e,f,_⟩ := shift_actions
  constructor <;> simp only [f0,map_smul,e,f,a,b,d] <;> rw [smul_comm]

/-- A full expansion, including inputs outside the balanced preparation. -/
theorem expand (v : C3) : ∃ a b d : ℂ, v = a • wave₀ + b • wave₁ + d • wave₂ := by
  refine ⟨(v 0+v 1+v 2)/3,(v 0+root^2*v 1+root*v 2)/3,
    (v 0+root*v 1+root^2*v 2)/3,?_⟩
  funext i
  fin_cases i <;> norm_num [wave₀,wave₁,wave₂,coords]
  · linear_combination -(v 1+v 2)/3 * root_sum
  · linear_combination -(v 0+v 2)/3 * root_sum - (2*v 1+root*v 2)/3 * primitive.pow_eq_one
  · linear_combination -(v 0+v 1)/3 * root_sum - (2*v 2+root*v 1)/3 * primitive.pow_eq_one

theorem channel_cube (q r c : ℂ) (v : C3) :
    (channel q r c : C3 → C3)^[3] v = cycleGain q r c • v := by
  obtain ⟨x,y,z,rfl⟩ := expand v
  obtain ⟨a,b,d⟩ := cycle q r c
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,map_smul,map_add,
    a,b,d,smul_smul,smul_add,cycleGain]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def onC (A : C3 →ₗ[ℂ] C3) (ψ : Six) : Six := fun h => A (ψ h)
def onH (B : H →ₗ[ℂ] H) (ψ : Six) : Six := fun h k => B (fun j => ψ j k) h

def fourStage (q r c : ℂ) (a b : ℝ) (ψ : Six) :=
  onC (core q r) (onH (phasePair a) (onC shift (onH (mix b) (onC (core c 1) ψ))))

theorem factor (q r c : ℂ) (a b : ℝ) (ψ : Six) :
    fourStage q r c a b ψ = transfer (channel q r c) (helicity a b) ψ := by
  have hm (v : Six) (i : Fin 2) : onH (mix b) v i =
      (Real.cos b : ℂ) • v i - (Complex.I * Real.sin b) • v (1-i) := rfl
  have hp (v : Six) (i : Fin 2) : onH (phasePair a) v i =
      Coherence.cis (if i = 0 then -a else a) • v i := rfl
  funext i k
  simp only [fourStage,onC,hp,hm,map_smul,map_sub,transfer,channel,helicity,
    LinearMap.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rfl

theorem right_inverse (χ : H) (hn : overlap χ χ = 1) (v : C3) :
    extract χ (prepare 1 χ v) = v := by rw [prepared_overlap,hn,one_mul,one_smul]

theorem injection (A : C3 →ₗ[ℂ] C3) (B : H →ₗ[ℂ] H) {χ : H} {μ : ℂ}
    (he : B χ = μ • χ) (v : C3) :
    transfer A B (prepare 1 χ v) = prepare 1 χ (μ • A v) := by
  funext h k
  have aux : (fun j => A (prepare 1 χ v j) k) = A v k • χ := by
    funext j
    simp [prepare,mul_comm]
  rw [transfer,aux,map_smul,he]
  simp [prepare]
  ring

/-- A1 assigns area to the squared norm. A2 and A3 specify the common
channel and a nonnegative real scalar. The output also makes sense at zero. -/
def incident (x : H) : ℝ := ‖x 0‖^2 + ‖x 1‖^2
def power (ψ : Six) := ∑ j, ∑ i, ‖ψ j i‖^2

theorem balance_norm (i : Fin 3) : ‖f0 i‖^2 = 1/3 := by
  simp [f0,wave₀,coords,Complex.norm_real,inv_pow,Real.sq_sqrt]

theorem preparation_power (x : H) (a : ℝ) :
    power (prepare a x f0) = a^2*incident x := by
  simp only [power,prepare,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,balance_norm]
  simp [Fin.sum_univ_two,incident]
  ring

theorem unique_output {I : ℝ} (hI : 0 ≤ I) (x : H) (ψ : Six) :
    (∃ a : ℝ, 0 ≤ a ∧ ψ = prepare a x f0 ∧ power ψ = I*incident x) ↔
      ψ = prepare (Real.sqrt I) x f0 := by
  constructor
  · rintro ⟨a,ha,rfl,hp⟩
    rw [preparation_power] at hp
    by_cases hx : incident x = 0
    · have hz : x = 0 := by
        unfold incident at hx
        funext i
        apply norm_eq_zero.mp
        fin_cases i
        · change ‖x 0‖ = 0
          nlinarith [sq_nonneg ‖x 1‖]
        · change ‖x 1‖ = 0
          nlinarith [sq_nonneg ‖x 0‖]
      funext i j
      simp [hz,prepare]
    · rw [← mul_right_cancel₀ hx hp,Real.sqrt_sq ha]
  · rintro rfl
    exact ⟨_,Real.sqrt_nonneg _,rfl,by rw [preparation_power,Real.sq_sqrt hI]⟩

theorem lens_output {θ : ℝ} (ht : θ ∈ Set.Icc (0:ℝ) (π/2)) (x : H) (ψ : Six) :
    (∃ a : ℝ, 0 ≤ a ∧ ψ = prepare a x f0 ∧ power ψ = MeasureRay.area θ*incident x) ↔
      ψ = prepare (Real.sqrt (MeasureRay.area θ)) x f0 := by
  apply unique_output
  have h := MeasureRay.area_strict.monotoneOn (show (0:ℝ) ∈ Set.Icc 0 (π/2) from
    ⟨le_rfl,by positivity⟩) ht ht.1
  simpa [MeasureRay.area] using h

theorem fixed_handoff (q r c : ℂ) {χ : H} {μ : ℂ} (hn : overlap χ χ = 1)
    (he : fixedB χ = μ • χ) (gain : ℂ) (x : H) (m : ℕ) (j : Fin 3) :
    extract χ ((transfer (channel q r c) fixedB)^[3*m+j.val] (prepare gain x f0)) =
      (gain * overlap χ x * μ^(3*m+j.val) * cycleGain q r c ^ m) •
        residue q c f0 (shift f0) (shift (shift f0)) j :=
  handoff (normalized_eigenbra (helicity_unitary _ _) hn he) (normalized_cycle q r c)
    gain x m j

end TriOctagon.Product
