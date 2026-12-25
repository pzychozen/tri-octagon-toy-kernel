module

public import TriOctagon.Transport
public import TriOctagon.Coherence

/-! PHASE §§5–6. Coordinate conventions are those of the frozen shell. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bearings
open Shell
open scoped Real

def centre (p : Panel) := panel p 0 0
def radius : ℝ := Real.sqrt 3 / 6

def support (p : Panel) : Point :=
  match p.val with
  | 0 => (Real.sqrt 3/2,-1/2,0)
  | 1 => (0,1,0)
  | _ => (-Real.sqrt 3/2,-1/2,0)

def ray (j : ℕ) : Point :=
  (Real.cos (-π/2+j*π/3),Real.sin (-π/2+j*π/3),0)

theorem odd_supports (p : Panel) : support p = ray (2*p.val+1) := by
  fin_cases p
  · change support 0 = ray 1
    rw [ray, show -π/2 + (1:ℕ)*π/3 = -(π/6) by push_cast; ring]
    norm_num [support, Real.cos_pi_div_six,Real.sin_pi_div_six]
  · change support 1 = ray 3
    rw [ray, show -π/2 + (3:ℕ)*π/3 = π/2 by push_cast; ring]
    norm_num [support]
  · change support 2 = ray 5
    rw [ray, show -π/2 + (5:ℕ)*π/3 = π/6+π by push_cast; ring,
      Real.cos_add_pi,Real.sin_add_pi]
    norm_num [support, Real.cos_pi_div_six,Real.sin_pi_div_six,neg_div]

theorem support_sign (p : Panel) : support p = -normal p := by
  fin_cases p <;> norm_num [support,normal,Prod.ext_iff,neg_div]

theorem centre_offset (p : Panel) : centre p = axis + radius • normal p := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [centre,axis,panel,radius,normal,Prod.ext_iff] <;>
    constructor <;> ring_nf <;> norm_num [h]

def line (base dir : Point) := {x | ∃ r : ℝ, x = base+r • dir}

theorem same_line (p : Panel) : line (centre p) (normal p) = line axis (support p) := by
  rw [support_sign,centre_offset]
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨-(radius+a),by rw [neg_smul_neg,add_smul,add_assoc]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨-a-radius,by rw [add_assoc, ← add_smul, add_sub_cancel, neg_smul, smul_neg]⟩

def rotor (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem rotor_coord (t : ℝ) : (rotor t).re = Real.cos t ∧ (rotor t).im = Real.sin t := by
  rw [rotor,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

def rodrigues (n : Point) (t : ℝ) (x : Point) : Point :=
  Real.cos t • x + Real.sin t • cross n x + ((1-Real.cos t)*dot n x) • n

theorem orientation (p : Panel) (t : ℝ) :
    rodrigues (support p) (-t) = rodrigues (normal p) t := by
  funext x
  rw [support_sign]
  simp [rodrigues,cross,dot,Prod.ext_iff]
  repeat' first | constructor | ring1

private theorem translate (n x : Point) (t a : ℝ) (hn : dot n n = 1) :
    rodrigues n t (x-a • n) = rodrigues n t x - a • n := by
  have hd : dot n (x-a • n) = dot n x-a := by
    unfold dot at hn
    simp [dot]
    linear_combination -a*hn
  have hc : cross n (x-a • n) = cross n x := by
    simp [cross]
    constructor
    · ring
    · constructor <;> ring
  rw [rodrigues,hc,hd,rodrigues]
  simp [Prod.ext_iff]
  repeat' first | constructor | ring1

theorem affine_axes (p : Panel) (t : ℝ) (x : Point) :
    centre p + rodrigues (normal p) t (x-centre p) =
      axis + rodrigues (support p) (-t) (x-axis) := by
  have hn : dot (normal p) (normal p) = 1 := by
    simp [dot, normal_horizontal, ← sq]
    exact normal_unit p
  rw [orientation,centre_offset,← sub_sub,translate _ _ _ _ hn,add_assoc,add_sub_cancel]

theorem decode_rotation (p : Panel) (t : ℝ) (w : ℂ) :
    decode p (rotor t * w) = rodrigues (normal p) t (decode p w) := by
  have ht : dot (normal p) (decode p w) = 0 := by
    simpa only [dot, mul_comm] using tangent_decode p w
  rw [rodrigues, ht, mul_zero, zero_smul, add_zero]
  simp [decode, tangent, ez, cross, normal_horizontal, (rotor_coord t).1, (rotor_coord t).2]
  constructor
  · ring
  · constructor
    · ring
    · left
      linear_combination -w.re*normal_unit p

theorem positioned_endpoint (p : Panel) (t : ℝ) (w : ℂ) :
    centre p + decode p (rotor t * w) =
      axis + rodrigues (support p) (-t) (centre p + decode p w - axis) := by
  rw [← affine_axes, add_sub_cancel_left, decode_rotation]

/-- The input domain uses ordinary lifts in a single interval. -/
def Admitted (x : Panel → ℂ) : Prop :=
  ∃ a : ℝ, ∀ p, 9/10 ≤ ‖x p‖ ∧ ‖x p‖ ≤ 11/10 ∧
    ∃ θ ∈ Set.Icc a (a+π/12), x p = (‖x p‖:ℂ)*rotor θ

theorem admitted_constant (t : ℝ) : Admitted (fun _ => rotor t) := by
  have hu : ‖rotor t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨t,fun p => ?_⟩
  rw [hu]
  exact ⟨by norm_num, by norm_num,t,⟨le_rfl, by linarith [Real.pi_pos]⟩,by simp⟩

def volume (x y z : Point) := dot (cross x y) z

/-- Coordinate definition of SO(3) by preservation of dot product
and oriented volume on a real linear automorphism. -/
def Proper (Q : Point ≃ₗ[ℝ] Point) : Prop :=
  (∀ x y, dot (Q x) (Q y) = dot x y) ∧
  ∀ x y z, volume (Q x) (Q y) (Q z) = volume x y z

def Implements (Q : Point ≃ₗ[ℝ] Point) (t : ℝ) : Prop :=
  ∀ x, Admitted x → ∀ p, Q (decode p (x p)) = decode p (rotor t * x p)

theorem unit_witness : Admitted (fun _ => 1) := by
  simpa [rotor] using admitted_constant 0

theorem imaginary_witness : Admitted (fun _ => Complex.I) := by
  have h : rotor (π/2) = Complex.I := by
    apply Complex.ext <;> simp [(rotor_coord _).1,(rotor_coord _).2]
  simpa [h] using admitted_constant (π/2)

theorem tangent_gram (t : ℝ) :
    dot (decode 0 (rotor t)) (decode 1 (rotor t)) =
    -1/2 + 3/2 * Real.sin t ^ 2 := by
  norm_num [dot,decode,tangent,cross,normal,ez,(rotor_coord t).1,(rotor_coord t).2]
  linear_combination -(Real.sin_sq_add_cos_sq t)/2

/-- Combine inputs 1 and i, since the same Q must work for both. -/
theorem universal_rotation (t : ℝ) :
    (∃ Q, Proper Q ∧ Implements Q t) ↔ ∃ k : ℤ, (k:ℝ)*(2*π) = t := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · rintro ⟨Q,⟨hQ,hvol⟩,h⟩
    have hr (p : Panel) : Q (decode p 1) = decode p (rotor t) := by
      simpa using h _ unit_witness p
    have hi := h _ imaginary_witness 0
    have hg := hQ (decode 0 1) (decode 1 1)
    rw [hr,hr,tangent_gram] at hg
    norm_num [dot,decode,tangent,cross,normal,ez] at hg
    have hs : Real.sin t = 0 := by nlinarith
    have hm : rotor t = (Real.cos t : ℂ) := by
      apply Complex.ext <;> simp [(rotor_coord _).1,(rotor_coord _).2,hs,
        -Complex.ofReal_cos]
    have hv := hvol (decode 0 1) (decode 1 1) (decode 0 Complex.I)
    rw [hr,hr,hi,hm] at hv
    norm_num [volume,dot,decode,tangent,cross,ez,normal,-Complex.ofReal_cos] at hv
    have hc : Real.cos t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa using hc : Real.cos t ^ 2 = (1 : ℝ)^2) with he|he
    · exact he
    · rw [he] at hv
      linarith [show 0 < Real.sqrt 3 by positivity]
  · intro hc
    have hs : Real.sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    have he : rotor t = 1 := by
      apply Complex.ext <;> simp [(rotor_coord _).1,(rotor_coord _).2,hc,hs]
    refine ⟨LinearEquiv.refl ℝ Point,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,?_⟩
    intro x hx p
    rw [he,one_mul]
    rfl

end TriOctagon.Bearings
