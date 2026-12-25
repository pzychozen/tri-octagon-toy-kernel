module

public import TriOctagon.OpeningClearance

/-! WT's two cyclic paths at width one. -/
@[expose] public section
noncomputable section
namespace TriOctagon.BrokenPaths
open Opening Bearings Real

def index (k i : Fin 3) : Fin 6 := ⟨(2*k.val+i.val)%6,Nat.mod_lt _ (by decide)⟩
def angle (j : Fin 6) := -π/2 + j.val*π/3
def node (u : Bool) (t : ℝ) (j : Fin 6) :=
  if j.val % 2 = 0 then vertex u t (angle j) r (1/2)
  else vertex u t (angle j) a h

def arc (u : Bool) (t : ℝ) (k : Fin 3) :=
  boundary u t (angle (index k 0)) (angle (index k 1)) (angle (index k 2))

def path (u : Bool) (t : ℝ) := ⋃ k, arc u t k

theorem next (k : Fin 3) : index k 2 = index (k+1) 0 := by revert k; decide

theorem concatenate (u : Bool) (t : ℝ) (k : Fin 3) :
    arc u t k =
      segment ℝ (node u t (index k 0)) (node u t (index k 1)) ∪
      segment ℝ (node u t (index k 1)) (node u t (index (k+1) 0)) := by
  have parity : ∀ j, (index j 0).val % 2 = 0 ∧ (index j 1).val % 2 ≠ 0 ∧
      (index j 2).val % 2 = 0 := by decide
  simp only [← next k,arc,boundary,node,ite_eq_left (parity k).1,ite_eq_right (parity k).2.1,
    ite_eq_left (parity k).2.2]

theorem endpoint (u : Bool) (t : ℝ) (k : Fin 3) :
    node u t (index (k+1) 0) ∈ arc u t k ∩ arc u t (k+1) := by
  rw [concatenate,concatenate]
  exact ⟨Or.inr (right_mem_segment ℝ _ _),Or.inl (left_mem_segment ℝ _ _)⟩

theorem elbow_height : 0 < h ∧ h < 1/2 := by
  unfold h
  constructor <;> nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem side (u : Bool) (t : ℝ) (j : Fin 6) : 0 < sign u * (node u t j).2 := by
  cases u <;> unfold node <;> split <;> simp [vertex,sign,elbow_height.1]

private theorem between {x y z : Pt} {s : ℝ} (h₁ : 0 < s*x.2) (h₂ : 0 < s*y.2)
    (hz : z ∈ segment ℝ x y) : 0 < s*z.2 := by
  obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hz
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  rw [show s*(p*x.2+q*y.2) = p*(s*x.2)+q*(s*y.2) by ring]
  rcases hp.eq_or_lt with h0|h0
  · subst p
    simp only [zero_add] at hpq
    simpa [hpq] using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 h₁) (mul_nonneg hq h₂.le)

theorem halfspace {u : Bool} {t : ℝ} {z : Pt} (hz : z ∈ path u t) :
    0 < sign u*z.2 := by
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
  rw [concatenate] at hk
  rcases hk with hk|hk <;> exact between (side u t _) (side u t _) hk

theorem separate (t : ℝ) : Disjoint (path true t) (path false t) := by
  apply Set.disjoint_left.mpr
  intro x hu hl
  have h₁ := halfspace hu
  have h₂ := halfspace hl
  simp [sign] at h₁ h₂
  linarith

def plane (A B C : ℝ) (p : Pt) := A*p.1.re + B*p.1.im + C*p.2

/-- An affine equation holding on the full upper route has zero normal. -/
theorem nonplanar (t A B C D : ℝ) (hp : ∀ z ∈ path true t, plane A B C z = D) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hv (k : Fin 3) : plane A B C (vertex true t (angle (index k 0)) r (1/2)) = D := by
    apply hp
    exact Set.mem_iUnion.mpr ⟨k,Or.inl (left_mem_segment ℝ _ _)⟩
  have he : plane A B C (vertex true t (angle (index 0 1)) a h) = D := by
    apply hp
    exact Set.mem_iUnion.mpr ⟨0,Or.inl (right_mem_segment ℝ _ _)⟩
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have hα : angle (index 0 0) = -(π/2) := by norm_num [angle,index]; ring
  have hβ : angle (index 1 0) = π/6 := by norm_num [angle,index]; ring
  have hγ : angle (index 2 0) = π-π/6 := by norm_num [angle,index]; ring
  simp [plane,vertex,sign,pose,hα,hβ,hγ,(rotor_coord _).1,(rotor_coord _).2,
    Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_six,Real.cos_pi_div_six] at h0 h1 h2 he
  have hr : 0 < r := by unfold r; positivity
  have ha : A = 0 := by
    apply (mul_eq_zero.mp (show A*(r*√3) = 0 by linarith)).resolve_right
    positivity
  subst A
  have hb : B = 0 := (mul_eq_zero.mp (show B*r = 0 by linarith)).resolve_right hr.ne'
  subst B
  exact ⟨rfl,rfl,(mul_eq_zero.mp (show C*(1/2-h) = 0 by linarith)).resolve_right
    (sub_pos.mpr elbow_height.2).ne'⟩

end TriOctagon.BrokenPaths
