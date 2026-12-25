module

public import TriOctagon.SignedBands

/-! SIM05 signed Darboux sums in squared component coordinates. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

def rate (z : ℝ) := theta (Real.sqrt z)
def leftNode (x y : ℝ) := (3*x+y)/4
def midNode (x y : ℝ) := (x+y)/2
def rightNode (x y : ℝ) := (x+3*y)/4

/-- x ≤ y. The endpoints are coarse (false) or quarter-step (true). -/
def quadrature (fine : Bool) (x y : ℝ) : Band :=
  if fine then
    ⟨(y-x)*((rate (leftNode x y)+rate (midNode x y)+rate (rightNode x y)+rate y)/4),
     (y-x)*((rate x+rate (leftNode x y)+rate (midNode x y)+rate (rightNode x y))/4)⟩
  else ⟨(y-x)*rate y,(y-x)*rate x⟩

private theorem segment {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (quadrature false x y).has (phi y-phi x) ∧
    (quadrature true x y).has (phi y-phi x) ∧
    (quadrature true x y).inside (quadrature false x y) := by
  let a := leftNode x y
  let b := midNode x y
  let c := rightNode x y
  have ha : x ≤ a := by unfold a leftNode; linarith
  have hb : a ≤ b := by unfold a leftNode b midNode; linarith
  have hc : b ≤ c := by unfold b midNode c rightNode; linarith
  have hd : c ≤ y := by unfold c rightNode; linarith
  have he (z w : ℝ) (hw : z ≤ w) : rate w ≤ rate z :=
    theta_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hw)
  obtain ⟨ha₁,ha₂⟩ := phi_secant hx ha
  obtain ⟨hb₁,hb₂⟩ := phi_secant (hx.trans ha) hb
  obtain ⟨hc₁,hc₂⟩ := phi_secant ((hx.trans ha).trans hb) hc
  obtain ⟨hd₁,hd₂⟩ := phi_secant (((hx.trans ha).trans hb).trans hc) hd
  have h₁ : a-x = (y-x)/4 := by unfold a leftNode; ring
  have h₂ : b-a = (y-x)/4 := by unfold b midNode a leftNode; ring
  have h₃ : c-b = (y-x)/4 := by unfold c rightNode b midNode; ring
  have h₄ : y-c = (y-x)/4 := by unfold c rightNode; ring
  rw [h₁] at ha₁ ha₂
  rw [h₂] at hb₁ hb₂
  rw [h₃] at hc₁ hc₂
  rw [h₄] at hd₁ hd₂
  have he₁ : (rate a+rate b+rate c+rate y)/4 ≥ rate y := by
    linarith only [he a b hb,he b c hc,he c y hd]
  have he₂ : (rate x+rate a+rate b+rate c)/4 ≤ rate x := by
    linarith only [he x a ha,he a b hb,he b c hc]
  have he₃ := mul_le_mul_of_nonneg_left he₁ (sub_nonneg.mpr h)
  have he₄ := mul_le_mul_of_nonneg_left he₂ (sub_nonneg.mpr h)
  refine ⟨?_,?_,he₃,he₄⟩
  · simpa [quadrature,Band.has,rate,mul_comm] using phi_secant hx h
  · change (y-x)*((rate a+rate b+rate c+rate y)/4) ≤ phi y-phi x ∧
      phi y-phi x ≤ (y-x)*((rate x+rate a+rate b+rate c)/4)
    unfold rate
    constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,hc₁,hc₂,hd₁,hd₂]

def signed (fine : Bool) (x y : ℝ) :=
  if y ≤ x then quadrature fine y x
  else Band.mk (-(quadrature fine x y).hi) (-(quadrature fine x y).lo)

theorem signed_segment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (signed false x y).has (phi x-phi y) ∧
    (signed true x y).has (phi x-phi y) ∧
    (signed true x y).inside (signed false x y) := by
  unfold signed
  split
  · exact segment hy (by assumption)
  · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩ := segment hx (show x ≤ y by linarith)
    exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,
      ⟨by dsimp; linarith,by dsimp; linarith⟩,neg_le_neg h₆,neg_le_neg h₅⟩

def numerator (fine : Bool) (p q : Vec) : Band :=
  ⟨∑ i, (signed fine (p i ^2) (q i ^2)).lo, ∑ i, (signed fine (p i ^2) (q i ^2)).hi⟩

theorem phi_component (x : ℝ) : phi (x^2) = d x ^ 2 := by
  rw [phi,d,Real.sqrt_sq_eq_abs,div_pow]

theorem numerator_bounds (p q : Vec) :
    (numerator false p q).has (norm (D p)^2-norm (D q)^2) ∧
    (numerator true p q).has (norm (D p)^2-norm (D q)^2) ∧
    (numerator true p q).inside (numerator false p q) := by
  have he (i : Fin 3) := signed_segment (sq_nonneg (p i)) (sq_nonneg (q i))
  simp only [phi_component] at he
  rw [norm_sq,norm_sq,sq,sq,← Finset.sum_sub_distrib]
  simp only [Band.has,Band.inside,numerator,D]
  exact ⟨⟨Finset.sum_le_sum (fun i _ => (he i).1.1),
    Finset.sum_le_sum fun i _ => (he i).1.2⟩,
    ⟨Finset.sum_le_sum (fun i _ => (he i).2.1.1),
    Finset.sum_le_sum fun i _ => (he i).2.1.2⟩,
    Finset.sum_le_sum (fun i _ => (he i).2.2.1),
    Finset.sum_le_sum fun i _ => (he i).2.2.2⟩

end TriOctagon.Speed
