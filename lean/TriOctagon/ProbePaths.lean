module

public import TriOctagon.Receiver
public import TriOctagon.OpeningClearance

/-! GM06. The delayed straight-line observation, its steady restriction,
and the frame and location of the PAIR-II center samples. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ProbePaths
open Shell Real

def source (y u v : Point) (a s : ℝ) : Point :=
  y + (a * cos (s/a)) • u + (a * sin (s/a)) • v

def direction (u v : Point) (a s : ℝ) :=
  (-sin (s/a)) • u + cos (s/a) • v

theorem arc_rate (y u v : Point) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (source y u v a) (direction u v a s) s := by
  have h := (hasDerivAt_id' s).div_const a
  have hd := (((h.cos.const_mul a).smul_const u).const_add y).add
    ((h.sin.const_mul a).smul_const v)
  have hc : a * (-sin (s/a) * (1/a)) = -sin (s/a) := by field_simp
  have hs : a * (cos (s/a) * (1/a)) = cos (s/a) := by field_simp
  rw [hc,hs] at hd
  exact hd

theorem unit_direction {u v : Point} (hu : dot u u = 1) (hv : dot v v = 1)
    (hp : dot u v = 0) (a s : ℝ) :
    dot (direction u v a s) (direction u v a s) = 1 := by
  simp [direction,dot] at *
  linear_combination sin (s/a)^2 * hu + cos (s/a)^2 * hv -
    2 * sin (s/a) * cos (s/a) * hp + Real.sin_sq_add_cos_sq (s/a)

def distance (P : Point) (γ : ℝ → Point) (s : ℝ) :=
  √(dot (P - γ s) (P - γ s))

def observe (d : ℝ → ℝ) (τ : ℝ → Point) (g c L t : ℝ) (p q : ℝ → ℝ → ℝ) : ℝ × Point :=
  (g/(4*π)*(∫ s in (0:ℝ)..L, p s (t - d s/c) / d s),
    (g/(4*π)) • (∫ s in (0:ℝ)..L, (q s (t - d s/c) / d s) • τ s))

theorem steady (P y u v : Point) {a : ℝ} (ha : 0 < a) (g c j t : ℝ) :
    let γ := source y u v a
    observe (distance P γ) (direction u v a) g c (2*π*a) t (fun _ _ => 0) (fun _ _ => j) =
      (0,(g*j/(4*π)) • (∫ s in (0:ℝ)..2*π*a, (distance P γ s)⁻¹ • deriv γ s)) := by
  dsimp only [observe]
  simp only [zero_div,intervalIntegral.integral_zero,mul_zero,(arc_rate y u v ha _).deriv,
    show ∀ s, j / distance P (source y u v a) s =
      j * (distance P (source y u v a) s)⁻¹ from fun _ => div_eq_mul_inv _ _,
    mul_smul,intervalIntegral.integral_smul]
  rw [← mul_smul,show g / (4*π) * j = g*j/(4*π) by ring]

def frame (t : ℝ) (v : Point) : Point :=
  (cos t*v.1 + sin t*v.2.2,sin t*v.1 - cos t*v.2.2,v.2.1)
def localTriple (t : ℝ) (p : Point) : Point :=
  (cos t*p.1 + sin t*p.2.1,p.2.2,sin t*p.1 - cos t*p.2.1)

theorem restore (t : ℝ) (p : Point) :
    frame t (localTriple t p) = p ∧ localTriple t (frame t p) = p := by
  simp [frame,localTriple,Prod.ext_iff]
  repeat' constructor
  all_goals first | linear_combination p.1 * Real.sin_sq_add_cos_sq t
                  | linear_combination p.2.1 * Real.sin_sq_add_cos_sq t
                  | linear_combination p.2.2 * Real.sin_sq_add_cos_sq t

def ψ (k : Fin 12) := π/2 + k.val*π/6

theorem bearings {k j : Fin 12} (hc : cos (ψ k) = cos (ψ j)) (hs : sin (ψ k) = sin (ψ j)) :
    k = j := by
  let d := (ψ k - ψ j)/2
  have he : cos (2*d) = 1 := by
    rw [show 2*d = ψ k - ψ j by unfold d; ring,cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq (ψ j)]
  rw [Real.cos_two_mul] at he
  have hs0 : sin d = 0 := by nlinarith [Real.sin_sq_add_cos_sq d]
  have h (i : Fin 12) : 0 ≤ (i.val:ℝ)*π ∧ (i.val:ℝ)*π < 12*π :=
    ⟨by positivity, mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) pi_pos⟩
  have hd : d = 0 := (sin_eq_zero_iff_of_lt_of_lt
    (by unfold d ψ; linarith [(h k).1,(h j).2])
    (by unfold d ψ; linarith [(h j).1,(h k).2])).mp hs0
  apply Fin.ext
  have hr : (k.val:ℝ) = (j.val:ℝ) := by
    apply mul_right_cancel₀ pi_pos.ne'
    unfold d ψ at hd
    linarith
  exact_mod_cast hr

abbrev Ring := ℕ × ℤ
def H : Finset Ring := {(3,2),(3,1),(3,0),(3,-1),(3,-2)}
def R : Finset Ring := {(2,0),(3,0),(4,0)}
def labels (S : Finset Ring) := S ×ˢ (Finset.univ : Finset (Fin 12))
def site (a : ℝ) (x : Ring × Fin 12) : Point :=
  (x.1.1*cos (ψ x.2), x.1.1*sin (ψ x.2), x.1.2*a)

theorem overlap : H ∩ R = {(3,0)} ∧ (labels H).card + (labels R).card = 96 ∧
    (labels (H ∩ R)).card = 12 := by decide

theorem sites {a : ℝ} (ha : 0 < a) : ((labels (H ∪ R)).image (site a)).card = 84 := by
  rw [Finset.card_image_iff.mpr]
  · decide
  rintro ⟨⟨ρ,z⟩,k⟩ hx ⟨⟨σ,w⟩,j⟩ hy he
  have pos : ∀ u ∈ H ∪ R, 0 < u.1 := by decide
  have hp : (0:ℝ) < ρ := by exact_mod_cast pos (ρ,z) (Finset.mem_product.mp hx).1
  simp only [site,Prod.mk.injEq] at he
  obtain ⟨hc,hs,hz⟩ := he
  have hw : z = w := by exact_mod_cast (mul_right_cancel₀ ha.ne' hz)
  have hh (n : ℕ) (t : ℝ) : (n*cos t)^2 + (n*sin t)^2 = (n:ℝ)^2 := by
    linear_combination (n:ℝ)^2 * Real.sin_sq_add_cos_sq t
  have hn := hh ρ (ψ k)
  rw [hc,hs,hh] at hn
  have hr : ρ = σ := by
    have ht : (ρ:ℝ) = σ := by nlinarith [Nat.cast_nonneg (α := ℝ) σ]
    exact_mod_cast ht
  subst σ w
  rw [bearings (mul_left_cancel₀ hp.ne' hc) (mul_left_cancel₀ hp.ne' hs)]

end TriOctagon.ProbePaths
