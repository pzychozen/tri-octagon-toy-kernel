module

public import TriOctagon.Decay

/-!
# GM01 E11. Static field energies and their directional variations

The gravitational coefficient k is 4πG and the magnetic coefficient is μ₀.
The solution tests use the field itself. Explicit conditions control both
the integrals and the absence of surface terms at spatial infinity.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.FieldWork

open Stores Decay MeasureTheory

abbrev Vector := V → V

private theorem plus {f g : Scalar} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

private theorem minus {f : Scalar} (hf : Integrable f) :
    Integrable (fun x => -f x) := hf.neg

theorem polynomial {a b c : Scalar} {J : ℝ → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hj : ∀ t, J t = ∫ x, (a x + t*b x) + t^2*c x) :
    HasDerivAt J (∫ x, b x) 0 := by
  have he : J = fun t => ((∫ x, a x) + t*(∫ x, b x)) + t^2*(∫ x, c x) := by
    funext t
    rw [hj, integral_add (plus ha (hb.const_mul t)) (hc.const_mul (t^2)),
      integral_add ha (hb.const_mul t), integral_const_mul, integral_const_mul]
  rw [he]
  simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, b x)).const_add (∫ x, a x)).add
    (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, c x)))

theorem linear {f g : Scalar} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) (i : Fin 3) (x : V) :
    d i (fun y => f y + t*g y) x = d i f x + t*d i g x := by
  have hd := (hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul t)
  simp only [d]
  rw [show (fun y => f y + t*g y) = f + t • g by rfl, hd.fderiv]
  rfl

def grad (φ : Scalar) (x : V) : V := fun i => d i φ x
def lap (φ : Scalar) (x : V) :=
  d 0 (d 0 φ) x + d 1 (d 1 φ) x + d 2 (d 2 φ) x

def grav (k : ℝ) (ρ φ : Scalar) (x : V) :=
  dot (grad φ x) (grad φ x) / (2*k) + ρ x * φ x

def gWork (k : ℝ) (ρ φ ψ : Scalar) (x : V) :=
  dot (grad φ x) (grad ψ x) / k + ρ x * ψ x

structure GTest (k : ℝ) (ρ φ ψ : Scalar) : Prop where
  regular : Differentiable ℝ φ
  parts : ∀ i, Test (d i φ) ψ i
  energy : Integrable (grav k ρ φ)
  square : Integrable (fun x => dot (grad ψ x) (grad ψ x) / (2*k))
  source : Integrable (fun x => ρ x * ψ x)

theorem gravity_parts {k : ℝ} {ρ φ ψ : Scalar} (h : GTest k ρ φ ψ) :
    Integrable (gWork k ρ φ ψ) ∧
    (∫ x, gWork k ρ φ ψ x) = ∫ x, (-lap φ x/k + ρ x) * ψ x := by
  have hr := plus (plus (h.parts 0).rightInt (h.parts 1).rightInt) (h.parts 2).rightInt
  have hl := plus (plus (h.parts 0).leftInt (h.parts 1).leftInt) (h.parts 2).leftInt
  refine ⟨(hr.div_const k).add h.source, ?_⟩
  have he (x : V) : (-lap φ x/k + ρ x) * ψ x =
      -(d 0 (d 0 φ) x * ψ x + d 1 (d 1 φ) x * ψ x + d 2 (d 2 φ) x * ψ x) / k +
      ρ x * ψ x := by unfold lap; ring
  simp only [gWork,grad,dot,he]
  rw [integral_add (hr.div_const k) h.source,integral_add ((minus hl).div_const k) h.source,
    integral_div,integral_div,integral_neg]
  simp only [integral_add (plus (h.parts 0).rightInt (h.parts 1).rightInt) (h.parts 2).rightInt,
    integral_add (plus (h.parts 0).leftInt (h.parts 1).leftInt) (h.parts 2).leftInt,
    integral_add (h.parts 0).rightInt (h.parts 1).rightInt,
    integral_add (h.parts 0).leftInt (h.parts 1).leftInt, parts (h.parts _)]
  ring

theorem gravity_variation {k : ℝ} {ρ φ ψ : Scalar} (h : GTest k ρ φ ψ) :
    HasDerivAt (fun t : ℝ => ∫ x, grav k ρ (fun y => φ y + t*ψ y) x)
      (∫ x, (-lap φ x/k + ρ x) * ψ x) 0 := by
  rw [← (gravity_parts h).2]
  apply polynomial h.energy (gravity_parts h).1 h.square
  intro t
  apply integral_congr_ae
  filter_upwards with x
  simp only [grav,gWork,dot,grad,linear h.regular (h.parts 0).right]
  ring

theorem gravity_half {k : ℝ} {ρ φ : Scalar} (h : GTest k ρ φ φ)
    (solution : ∀ x, -lap φ x/k + ρ x = 0) :
    (∫ x, grav k ρ φ x) = (∫ x, ρ x * φ x) / 2 := by
  obtain ⟨hi,he⟩ := gravity_parts h
  simp only [solution, zero_mul, integral_zero] at he
  rw [show grav k ρ φ = fun x => (gWork k ρ φ φ x + ρ x * φ x)/2 by
        funext x; unfold grav gWork; ring,
      integral_div, integral_add hi h.source, he, zero_add]

def comp (A : Vector) (i : Fin 3) := fun x => A x i

def curl (A : Vector) (x : V) : V :=
  ![d 1 (comp A 2) x - d 2 (comp A 1) x,
    d 2 (comp A 0) x - d 0 (comp A 2) x,
    d 0 (comp A 1) x - d 1 (comp A 0) x]

def field (μ : ℝ) (M A : Vector) (x : V) : V :=
  μ⁻¹ • curl A x - M x

def mag (μ : ℝ) (M A : Vector) (x : V) :=
  dot (curl A x) (curl A x) / (2*μ) - dot (M x) (curl A x)

private def Same (f g : Scalar) :=
  Integrable f ∧ Integrable g ∧ (∫ x, f x) = ∫ x, g x

private theorem add_same {a b c e : Scalar} (u : Same a b) (v : Same c e) :
    Same (fun x => a x + c x) (fun x => b x + e x) :=
  ⟨plus u.1 v.1, plus u.2.1 v.2.1, by rw [integral_add u.1 v.1, integral_add u.2.1 v.2.1,
    u.2.2, v.2.2]⟩

private theorem curl_term {f g z : Scalar} {i j : Fin 3} (u : Test f g i) (v : Test f z j) :
    Same (fun x => f x * (d i g x - d j z x))
      (fun x => d j f x * z x - d i f x * g x) := by
  simp only [Same,mul_sub]
  exact ⟨u.rightInt.sub v.rightInt, v.leftInt.sub u.leftInt, by
    rw [integral_sub u.rightInt v.rightInt,integral_sub v.leftInt u.leftInt, parts u, parts v]
    ring⟩

theorem curl_parts {H W : Vector}
    (test : ∀ a b c, Test (comp H a) (comp W b) c) :
    Integrable (fun x => dot (H x) (curl W x)) ∧
    (∫ x, dot (H x) (curl W x)) = ∫ x, dot (curl H x) (W x) := by
  have hs := add_same (add_same (curl_term (test 0 2 1) (test 0 1 2))
    (curl_term (test 1 0 2) (test 1 2 0))) (curl_term (test 2 1 0) (test 2 0 1))
  refine ⟨hs.1,hs.2.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with x
  simp [dot,curl,comp]
  ring

structure MTest (μ : ℝ) (M A W : Vector) : Prop where
  regular : ∀ i, Differentiable ℝ (comp A i)
  tests : ∀ a b c, Test (comp (field μ M A) a) (comp W b) c
  energy : Integrable (mag μ M A)
  square : Integrable (fun x => dot (curl W x) (curl W x) / (2*μ))

theorem magnetic_variation {μ : ℝ} {M A W : Vector} (h : MTest μ M A W) :
    HasDerivAt (fun t : ℝ => ∫ x, mag μ M (fun y => A y + t • W y) x)
      (∫ x, dot (curl (field μ M A) x) (W x)) 0 := by
  obtain ⟨hi,he⟩ := curl_parts h.tests
  rw [← he]
  apply polynomial h.energy hi h.square
  intro t
  apply integral_congr_ae
  filter_upwards with x
  have hl (i j : Fin 3) :
      d i (comp (fun y => A y + t • W y) j) x =
      d i (comp A j) x + t * d i (comp W j) x :=
    linear (h.regular j) (h.tests 0 j 0).right _ _ _
  have hc : curl (fun y => A y + t • W y) x = curl A x + t • curl W x := by
    funext i
    fin_cases i <;> simp [curl,hl] <;> ring
  simp only [mag,hc,field,dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem magnetic_half {μ : ℝ} {M A : Vector} (h : MTest μ M A A)
    (solution : ∀ x, curl (field μ M A) x = 0) :
    (∫ x, mag μ M A x) = -(∫ x, dot (M x) (curl A x)) / 2 := by
  obtain ⟨hi,he⟩ := curl_parts h.tests
  have hs : Integrable (fun x => dot (M x) (curl A x)) := by
    convert h.square.sub h.energy using 1
    funext x
    simp only [Pi.sub_apply,mag]
    ring
  have hz : (∫ x, dot (field μ M A x) (curl A x)) = 0 := by
    rw [he]
    simp [solution,dot]
  have hq : mag μ M A =
      fun x => (dot (field μ M A x) (curl A x) - dot (M x) (curl A x))/2 := by
    funext x
    simp only [mag,field,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hq,integral_div,integral_sub hi hs,hz,zero_sub]

/-- In the far-field model replace each cross integral by the field at the other centre
paired with its total mass and dipole. Self terms remain arbitrary. -/
def pairing (a f : Source) := a.1*f.1 - dot a.2 f.2
def coupling (a F : V → Source) (x : V) := pairing (a x) (F x)
def half (a F : V → Source) := (∫ x, coupling a F x) / 2

theorem remove_self (G C : ℝ) (a b : Source) (x : V)
    (A B F H : V → Source)
    (haa : Integrable (coupling A F)) (hab : Integrable (coupling A H))
    (hba : Integrable (coupling B F)) (hbb : Integrable (coupling B H))
    (ab : (∫ p, coupling A H p) =
      pairing a (Stores.field G C (MomentLaw.magnitude x) (Forces.unit x) b))
    (ba : (∫ p, coupling B F p) =
      pairing b (Stores.field G C (MomentLaw.magnitude x) (-Forces.unit x) a)) :
    half (A+B) (F+H) - half A F - half B H = Forces.potential G C a b x := by
  have he : coupling (A+B) (F+H) =
      fun p => (coupling A F p + coupling A H p) + (coupling B F p + coupling B H p) := by
    funext p
    simp only [coupling,pairing,Pi.add_apply,Prod.fst_add,Prod.snd_add,dot]
    ring
  have hp (r : ℝ) (n : V) :
      (pairing a (Stores.field G C r n b) + pairing b (Stores.field G C r (-n) a))/2 =
        Stores.energy G C r n a b := by
    simp only [pairing,Stores.field,dot,Stores.energy,Work.gravity,Pi.neg_apply]
    ring
  unfold half
  rw [he,integral_add (plus haa hab) (plus hba hbb), integral_add haa hab, integral_add hba hbb,
    ab,ba, Forces.pair_energy,← hp]
  ring

end TriOctagon.FieldWork
