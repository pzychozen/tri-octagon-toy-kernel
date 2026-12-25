module

public import TriOctagon.NativeDisk

/-!
# GM06 C16. The signed reading at a finite receiver

The source charts can use any centered orthonormal polar frames.
The position of each source center, its orienting normal, the +y
receiver normal and the xz receiver plane are fixed explicitly.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NativeRim

open Green Stores Translation DiskSource DiskBundle Real Set Loops MomentLaw
open ReceiverBound NativeDisk

abbrev Frames := Fin 3 → Frame
def ray (θ : ℝ) : V := ![sin θ,0,cos θ]

theorem speed (θ : ℝ) : dot (ray θ) (ray θ) = 1 := by
  simp [ray,dot]
  nlinarith [sin_sq_add_cos_sq θ]

def path (R ℓ : ℝ) (A : Frames) (i : Fin 3) (θ : ℝ) : DiskSource.Path where
  start := fun r φ => centerAt R ℓ i + r • (A i).dir φ
  v := ray θ
  normal := n i
  test := y
  speed := speed θ
  unit₁ := (axes i).2
  unit₂ := units.2

def neighborhood (a : ℝ) := Ioo (-(2*a)) (2*a)

structure Integrals (R ℓ a g α : ℝ) (A : Frames) : Prop where
  base : ∀ i θ t, t ∈ neighborhood a → Good a (kernel (path R ℓ A i θ) t)
  d1 : ∀ i θ t, t ∈ neighborhood a → Good a (DiskSource.slope (path R ℓ A i θ) t)
  d2 : ∀ i θ t, t ∈ neighborhood a → Good a (curve (path R ℓ A i θ) t)
  obs : Good a (response kernel (path R ℓ A) a g (j α))

variable {R ℓ a g α : ℝ} {A : Frames}

theorem clearance (hℓ : 0 ≤ ℓ) {r t : ℝ} (hr : 0 ≤ r)
    (i : Fin 3) (θ φ : ℝ) :
    R-ℓ-r-|t| ≤ magnitude (loc (path R ℓ A i θ) t r φ) := by
  let x := centerAt R ℓ i + r • (A i).dir φ
  have hb : R-ℓ-r ≤ dot z x := distance i (A i) φ hℓ hr
  have ht := NewtonKernel.project units.1 (ray θ)
  rw [magnitude,speed,sqrt_one] at ht
  have hl := neg_le_abs (t*dot z (ray θ))
  rw [abs_mul] at hl
  have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
  apply le_trans _ (vertical units.1)
  change _ ≤ dot z (x + t • ray θ)
  rw [show dot z (x + t • ray θ) = dot z x + t*dot z (ray θ) by
      simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring]
  linarith

theorem bundle (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hR : 0 < R-ℓ-3*a) (hi : Integrals R ℓ a g α A) :
    Bundle (path R ℓ A) a a (R-ℓ-3*a) (R-ℓ-2*a) (neighborhood a) := by
  refine ⟨by intros; rfl,by intros; rfl,by intros; rfl,?_,?_,?_,?_⟩
  · intro i θ
    change ray θ = cos θ • ray 0 + sin θ • ray (π/2)
    funext k
    fin_cases k <;> simp [ray]
  · exact fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro i θ
    refine ⟨hR,isOpen_Ioo,?_,hi.base i θ,hi.d1 i θ,hi.d2 i θ⟩
    intro t ht r hr φ _
    have hu : |t| < 2*a := abs_lt.mpr ht
    exact le_trans (by linarith [hr.2]) (clearance hℓ hr.1 i θ φ)
  · intro i θ t ht r hr φ _
    have hu := abs_of_nonneg ht.1
    exact le_trans (by linarith [ht.2,hr.2]) (clearance hℓ hr.1 i θ φ)

theorem point_error (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hg : 0 < g) (hR : 0 < R-ℓ-3*a)
    (hi : Integrals R ℓ a g α A) :
    |response kernel (path R ℓ A) a g (j α) 0 0 - leading g α a R| ≤
      g*weight α * part ℓ a R := by
  have hk (i) : kernel (path R ℓ A i 0) 0 = values (centerAt R ℓ i) (n i) y (A i) := by
    funext r θ
    simp [kernel,loc,path,values]
  have hz : (0:ℝ) ∈ neighborhood a := ⟨by linarith,by linarith⟩
  rw [response,← central_sum (by linarith : 0 < R),← Finset.sum_sub_distrib,← weight_sum,
    Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hv := hi.base i 0 0 hz
  rw [hk] at hv ⊢
  exact NativeDisk.one α i (A i) hℓ ha hg (by linarith) hv

theorem three_terms (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hg : 0 < g) (hR : 0 < R-ℓ-3*a)
    (hi : Integrals R ℓ a g α A) :
    |average a (response kernel (path R ℓ A) a g (j α)) - leading g α a R| ≤
      error g α ℓ a R := by
  have hv := estimate (bundle hℓ ha hR hi) hg ha ha (by linarith) (j α) hi.obs
  rw [weight_sum] at hv
  refine (abs_sub_le _ (response kernel (path R ℓ A) a g (j α) 0 0) _).trans
    ((add_le_add hv (point_error hℓ ha hg hR hi)).trans_eq ?_)
  unfold error part
  ring

def reading (R ℓ a g α : ℝ) (A : Frames) :=
  average a (response kernel (path R ℓ A) a g (j α))

theorem reversal (R ℓ a g α : ℝ) (A : Frames) :
    reading R ℓ a g (-α) A = -reading R ℓ a g α A := by
  have he (i : Fin 3) : j (-α) i = -j α i := by
    fin_cases i <;> simp [j,vec,launch] <;> ring
  simp only [reading,average,disk,response,he,mul_neg,neg_div,neg_mul,Finset.sum_neg_distrib,
    intervalIntegral.integral_neg]

variable {w : ℝ} {p : Chart}

theorem measure (hg : 0 < g) (hw : 0 < w) (hR : 100*w ≤ R)
    (hi : Integrals R (w*Kc) (w*radius) g α A)
    (hr : Green.Regular p (w*radius))
    (he : ∀ t ∈ Icc 0 (w*radius), ∀ θ ∈ Icc 0 (2*π),
      Green.curl p t θ = response kernel (path R (w*Kc) A) (w*radius) g (j α) t θ) :
    |Contour.continuousReading (rim p (w*radius)) (w*radius) -
      leading g α (w*radius) R| ≤ error g α (w*Kc) (w*radius) R := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ReceiverBound.positive hw
  have ha : 0 < w*radius := by linarith
  have hx : average (w*radius) (Green.curl p) = reading R (w*Kc) (w*radius) g α A := by
    unfold reading average disk
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    apply congrArg (fun x => t*x)
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he t (by simpa [uIcc_of_le ha.le] using ht) θ
      (by simpa [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2*π)] using hθ)
  rw [stokes ha hr,hx]
  exact three_terms h₁.le ha hg (by linarith) hi

theorem signed (hg : 0 < g) (hw : 0 < w) (hα : 0 < α) (hR : 100*w ≤ R)
    (hi : Integrals R (w*Kc) (w*radius) g α A) :
    |reading R (w*Kc) (w*radius) g α A - leading g α (w*radius) R| <
      |leading g α (w*radius) R|/3 ∧
    reading R (w*Kc) (w*radius) g α A < 0 ∧
    0 < reading R (w*Kc) (w*radius) g (-α) A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ReceiverBound.positive hw
  have hm := three_terms h₁.le (by linarith) hg (by linarith) hi
  have hn := (ReceiverBound.sign hg hw hα hR hm).2
  rw [reversal]
  exact ⟨hm.trans_lt (budget hg hw hα.ne' hR), neg_pos.mp hn, hn⟩

theorem sampled (hg : 0 < g) (hw : 0 < w) (hα : 0 < α)
    (hi : Integrals (100*w) (w*Kc) (w*radius) g α A)
    (hr : Green.Regular p (w*radius))
    (he : ∀ t ∈ Icc 0 (w*radius), ∀ θ ∈ Icc 0 (2*π),
      Green.curl p t θ = response kernel (path (100*w) (w*Kc) A) (w*radius) g (j α) t θ)
    (closed : rim p (w*radius) (2*π) = rim p (w*radius) 0)
    (hc : ContDiffOn ℝ 2 (rim p (w*radius)) (uIcc 0 (2*π)))
    (hd : ∀ x, |iteratedDerivWithin 2 (rim p (w*radius)) (uIcc 0 (2*π)) x| ≤
      Contour.curvature g α (w*radius) (100*w - w*Kc - 2*(w*radius))) :
    Contour.sample (rim p (w*radius)) (w*radius) 1024 < 0 := by
  obtain ⟨_,h₂,_,h₄⟩ := ReceiverBound.positive hw
  exact Contour.sample_sign hg hw hα (by linarith) closed hc hd (measure hg hw le_rfl hi hr he)

end TriOctagon.NativeRim
