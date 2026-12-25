module

public import TriOctagon.StripLimit

/-! Five real coordinates for the positive host slice. -/
@[expose] public section
noncomputable section
namespace TriOctagon.BranchChart
open Strip Alternating Native Readouts Filter Topology
open scoped ComplexConjugate
abbrev U := Wells 3
def a (u : U) := Real.sqrt (u 0^2 + u 1^2)
def r (u : U) := Real.sqrt (u 0^2 + u 1^2 + u 2^2)
def basis (u : U) (b : Bool) (i : ZMod 3) : ℝ :=
  if b then
    (if i = 0 then u 0*u 2 else if i = 1 then u 1*u 2 else -(a u)^2)/(a u*r u)
  else (if i = 0 then u 1 else if i = 1 then -u 0 else 0)/a u
def dot (v w : U) := v 0*w 0 + v 1*w 1 + v 2*w 2

def slice (u : U) (z : V) (i : ZMod 3) : ℂ :=
  ⟨u i + (if i = 0 then z 0 else if i = 1 then z 1 else z 2),
    basis u false i * z 3 + basis u true i * z 4⟩
def proj (u : U) (x : Tri) : V :=
  ![(x 0).re - u 0,(x 1).re - u 1,(x 2).re - u 2,
    dot (basis u false) (fun i => (x i).im),dot (basis u true) (fun i => (x i).im)]
def q (p : Model) (z : V) := proj p.u (quotient p (slice p.u z))

theorem a_sq (u : U) : a u ^ 2 = u 0^2 + u 1^2 := Real.sq_sqrt (by positivity)
theorem r_sq (u : U) : r u ^ 2 = u 0^2 + u 1^2 + u 2^2 := Real.sq_sqrt (by positivity)

theorem reflect_coord (z : V) (i : Fin 5) :
    reflect z i = if i.val < 3 then z i else -z i := rfl

theorem equivariant (p : Model) (z : V) : q p (reflect z) = reflect (q p z) := by
  have he : slice p.u (reflect z) = mirror (slice p.u z) := by
    funext i
    apply Complex.ext <;> norm_num [slice,reflect_coord,mirror]
    ring
  rw [q,he,quotient_mirror,q]
  funext i
  fin_cases i <;> norm_num [reflect_coord,proj,mirror,dot] <;> ring

theorem shape_limit {p : Model} {z : V} {d : M} (h : q p z = reflect z)
    (hD : HasFDerivAt (q p) (derivative d) z) (hd : Held D T d) :
    ∀ᶠ y in 𝓝 z, Tendsto (fun n : ℕ => (q p ∘ q p)^[n] y) atTop (𝓝 z) :=
  local_attraction h (Eventually.of_forall fun _ => equivariant _ _) hD hd

private theorem z1 : (1:ZMod 3) ≠ 0 := by decide
private theorem z2 : (2:ZMod 3) ≠ 0 := by decide
private theorem z3 : (2:ZMod 3) ≠ 1 := by decide

theorem orthogonal {u : U} (hu : 0 < u 0) :
    dot (basis u false) (basis u false) = 1 ∧
    dot (basis u false) (basis u true) = 0 ∧
    dot (basis u true) (basis u true) = 1 ∧
    dot u (basis u false) = 0 ∧ dot u (basis u true) = 0 := by
  have ha : 0 < a u := by unfold a; positivity
  have hr : 0 < r u := by unfold r; positivity
  simp only [dot,basis,Bool.false_eq_true,ite_false,ite_true,z1,z2,z3]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> (try simp only [show a u ^ 4 = (a u ^ 2)^2 by ring,
    a_sq,r_sq]) <;> ring

theorem read_slice {u : U} (hu : 0 < u 0) (z : V) : proj u (slice u z) = z := by
  obtain ⟨h₁,h₂,h₃,_⟩ := orthogonal hu
  funext i
  fin_cases i <;> norm_num [proj,slice,z1,z2,z3,dot] at *
  · linear_combination z 3*h₁ + z 4*h₂
  · linear_combination z 3*h₂ + z 4*h₃

theorem span {u y : U} (hu : 0 < u 0) (h₁ : dot (basis u false) y = 0)
    (h₂ : dot (basis u true) y = 0) (h₃ : dot u y = 0) : y = 0 := by
  have ha : 0 < a u := by unfold a; positivity
  have hr : 0 < r u := by unfold r; positivity
  simp [dot,basis,z2,z3] at h₁ h₂ h₃
  field_simp at h₁ h₂
  have h₂' : y 2 = 0 := by
    apply mul_left_cancel₀ (by positivity : (u 0^2 + u 1^2 + u 2^2) ≠ 0)
    rw [a_sq] at h₂
    linear_combination u 2*h₃ - h₂
  rw [h₂'] at h₃
  funext i
  apply mul_left_cancel₀ (by positivity : (u 0^2 + u 1^2) ≠ 0)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases hi with rfl|rfl|rfl <;> rw [Pi.zero_apply, mul_zero]
  · linear_combination u 1*h₁ + u 0*h₃
  · linear_combination -u 0*h₁ + u 1*h₃
  · rw [h₂',mul_zero]

theorem on_plane (p : Model) (x : Tri) :
    (anchor p x).im = dot p.u (fun i => (x i).im) := by
  have he : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [anchor,he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp [dot,add_assoc]

theorem identify {p : Model} (hu : 0 < p.u 0) {x y : Tri}
    (hx : (anchor p x).im = 0) (hy : (anchor p y).im = 0)
    (h : proj p.u x = proj p.u y) : x = y := by
  have hs (i : Fin 5) := congrFun h i
  have h₁ := hs 3
  have h₂ := hs 4
  rw [on_plane] at hx hy
  norm_num [proj,dot] at h₁ h₂
  unfold dot at hx hy
  have hi := span (y:=fun i => (x i).im - (y i).im) hu
    (by unfold dot; linarith only [h₁]) (by unfold dot; linarith only [h₂])
    (by unfold dot; linarith only [hx,hy])
  funext i
  refine Complex.ext ?_ (sub_eq_zero.mp (congrFun hi i))
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 :=
    (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases hi' with rfl|rfl|rfl
  · simpa [proj] using hs 0
  · simpa [proj] using hs 1
  · simpa [proj] using hs 2

theorem exchange {p : Model} (hu : 0 < p.u 0) {z : V}
    (hs : Positive p (slice p.u z)) (hl : regular p (slice p.u z))
    (hg : anchor p (F p (slice p.u z)) ≠ 0)
    (he : q p z = reflect z) (hn : z 3 ≠ 0 ∨ z 4 ≠ 0) :
    Exchanged p (slice p.u z) := by
  have hm : slice p.u (reflect z) = mirror (slice p.u z) := by
    funext i
    apply Complex.ext <;> norm_num [slice,reflect_coord,mirror]
    ring
  refine ⟨hs,hl,hg,?_,?_⟩
  · apply identify hu
    · rw [quotient,gauge,anchor_rotate,phase,map_div₀,Complex.conj_ofReal,
        div_mul_eq_mul_div,mul_comm (conj _) _,Complex.mul_conj]
      simp
    · obtain ⟨r,_,h⟩ := hs
      rw [anchor_mirror,h,Complex.conj_ofReal]; rfl
    · rw [← hm,read_slice hu]; exact he
  · intro h
    rw [← hm] at h
    have ht := congrArg (proj p.u) h
    rw [read_slice hu,read_slice hu] at ht
    rcases hn with hd|hd
    · have hd' := congrFun ht 3
      norm_num [reflect_coord] at hd'
      apply hd; linarith
    · have hd' := congrFun ht 4
      norm_num [reflect_coord] at hd'
      apply hd; linarith

end TriOctagon.BranchChart
