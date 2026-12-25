module

public import TriOctagon.D1Rows

/-! Solving the seven projected rows recovers DA2 and DA3.
The only possible linear degeneracy used here is at 3h = 1. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift
open scoped Real

variable {h u v a b f l m U V A B F L M : ℝ}

theorem Rows.unique (hh : h ∈ rangeH) (p : Rows h u v a b f l m) (q : Rows h U V A B F L M) :
    u = U ∧ v = V ∧ a = A ∧ b = B ∧ f = F ∧ l = L ∧ m = M := by
  have hd : 1-3*h ≠ 0 := by linarith [hh.2]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have he : √3*(u-U) = v-V := by
    linear_combination -√3/9*p.re₁ + √3/9*q.re₁ + ((v-V)/3)*hs
  have hu : v-V + 3*(l-L) = 0 := by linarith only [p.im₁,q.im₁,he]
  have hl : l = L := by
    apply mul_left_cancel₀ hd
    linarith only [p.proj₁,q.proj₁,hu]
  subst L
  have hv : v = V := by linarith only [hu]
  subst V
  have hh' : u = U := by linarith only [p.re₁,q.re₁]
  subst U
  have hi : 2*(a-A) + (b-B) = 0 := by linarith only [p.re₂,q.re₂,p.middle,q.middle]
  have hj : -9*(a-A) = √3*(f-F) := by linarith only [hi,p.re₂,q.re₂]
  have hx : √3*((b-a)-(B-A)) = f-F := by
    linear_combination √3*hi + √3/3*hj + ((f-F)/3)*hs
  have hy : f-F + 3*(m-M) = 0 := by linarith only [p.im₂,q.im₂,hx]
  have hm : m = M := by
    apply mul_left_cancel₀ hd
    linarith only [p.proj₂,q.proj₂,hy]
  subst M
  have hf : f = F := by linarith only [hy]
  subst F
  have ha : a = A := by linarith only [hj]
  exact ⟨rfl,rfl,ha,by linarith only [hi,ha],rfl,rfl,rfl⟩

def u₁ (h : ℝ) := -(3*h+2)/(3*h-1)
def v₁ (h : ℝ) := √3*(3*h-10)/(3*(3*h-1))
def u₂ (h : ℝ) := -(108*h^3+27*h^2+828*h-760)/(6*(3*h-1)^3)
def middle₂ (h : ℝ) := -(54*h^3-270*h^2-261*h+592)/(3*(3*h-1)^3)
def v₂ (h : ℝ) := -√3*(3*h-10)*(45*h-68)/(2*(3*h-1)^3)
def d₁ (h : ℝ) := √3/(3*h-1)
def d₂ (h : ℝ) := √3*(18*h^2-129*h+200)/(2*(3*h-1)^3)

set_option maxHeartbeats 1600000 in
theorem Rows.solved (hh : h ∈ rangeH) :
    Rows h (u₁ h) (v₁ h) (u₂ h) (middle₂ h) (v₂ h) (d₁ h) (d₂ h) := by
  have hd : 3*h-1 ≠ 0 := by linarith [hh.2]
  constructor <;> simp only [u₁,v₁,u₂,middle₂,v₂,d₁,d₂] <;> field_simp <;> ring_nf
  all_goals rw [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]; ring

theorem Rows.intensity (hh : h ∈ rangeH) (p : Rows h u v a b f l m) :
    weightedThird h u v a b l m = 2*cD h := by
  rw [← lowerJet_coefficient hh]
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_,_⟩ := (Rows.solved hh).unique hh p
  have hd : 10-3*h ≠ 0 := by linarith [hh.2]
  rw [show l = -3*v₁ h/(10-3*h) by rw [eq_div_iff hd,mul_comm]; exact p.proj₁,
    show m = -3*(v₂ h-u₁ h*v₁ h)/(10-3*h) by rw [eq_div_iff hd,mul_comm]; exact p.proj₂]
  rfl

end TriOctagon.D1
