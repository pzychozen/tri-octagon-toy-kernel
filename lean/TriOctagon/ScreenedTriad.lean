module

public import TriOctagon.D1Border
public import TriOctagon.Graph

/-! NRG's weak unequal-background response on the triad of GM01.
The independent variable is the well perturbation, with no conversion
to physical length or time. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ScreenedTriad
open Filter Topology

abbrev Site := ZMod 3
abbrev V := Site → ℝ
def total (y : V) := y 0 + y 1 + y 2
def fixed (ε k g : ℝ) (κ : V) (η : ℝ) (y : V) : V := fun i =>
  ε*(√k + y i)*(η*κ i - 2*√k*y i - (y i)^2) + g*(total y - 3*y i)
def screen (ε k g : ℝ) (y : V) : V := fun i => (2*ε*k+3*g)*y i - g*total y
def response (ε k g : ℝ) (κ : V) : V := fun i => ε*√k*κ i/(2*ε*k+3*g)

variable {ε k g : ℝ} {κ : V}

theorem kernel_zero (hε : 0 < ε) (hk : 0 < k) (hd : 0 < 2*ε*k+3*g)
    {v : V} (hv : screen ε k g v = 0) : v = 0 := by
  have h (i : Site) : (2*ε*k+3*g)*v i - g*total v = 0 := congrFun hv i
  have hs : total v = 0 := by
    apply mul_left_cancel₀ (show 2*ε*k ≠ 0 by positivity)
    have ha := h 0
    have hb := h 1
    have hc := h 2
    unfold total at *
    linear_combination ha+hb+hc
  funext i
  have hi := h i
  rw [hs,mul_zero,sub_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hd.ne'

theorem solve (hε : 0 < ε) (hk : 0 < k) (hd : 0 < 2*ε*k+3*g)
    (hκ : total κ = 0) (v : V) :
    screen ε k g v = (fun i => ε*√k*κ i) ↔ v = response ε k g κ := by
  have ht : total (response ε k g κ) = 0 := by
    unfold total response
    unfold total at hκ
    rw [← add_div,← add_div,← mul_add,← mul_add,hκ,mul_zero,zero_div]
  have ho : screen ε k g (response ε k g κ) = (fun i => ε*√k*κ i) := by
    funext i
    rw [screen,ht,mul_zero,sub_zero,response,mul_div_cancel₀ _ hd.ne']
  rw [← ho]
  refine ⟨fun he => sub_eq_zero.mp (kernel_zero hε hk hd ?_),fun he => by rw [he]⟩
  funext i
  have h := congrFun he i
  simp only [screen,total,Pi.sub_apply,Pi.zero_apply] at h ⊢
  linear_combination h

theorem fixed_deriv (hk : 0 < k) (ε g : ℝ) (κ : V) {y : ℝ → V} {p : ℝ → ℝ} {d : ℝ} {v : V}
    (hy : HasDerivAt y v 0) (hp : HasDerivAt p d 0) (h₀ : y 0 = 0) (hp₀ : p 0 = 0) :
    HasDerivAt (fun t => fixed ε k g κ (p t) (y t))
      (fun i => d*(ε*√k*κ i) - screen ε k g v i) 0 := by
  have h := hasDerivAt_pi.mp hy
  have hs := ((h 0).fun_add (h 1)).fun_add (h 2)
  refine hasDerivAt_pi.mpr fun i => ?_
  have hu := (((h i).const_add (√k)).const_mul ε).fun_mul
    (((hp.mul_const (κ i)).fun_sub ((h i).const_mul (2*√k))).fun_sub ((h i).fun_pow 2))
  have hv := hu.fun_add ((hs.fun_sub ((h i).const_mul 3)).const_mul g)
  convert hv using 1
  · rfl
  simp only [h₀,hp₀,Pi.zero_apply,screen,total]
  linear_combination 2*ε*v i*(Real.sq_sqrt hk.le)

theorem analytic_branch (hε : 0 < ε) (hk : 0 < k) (hd : 0 < 2*ε*k+3*g)
    (hκ : total κ = 0) :
    ∃ y : ℝ → V, D1.Germ (fixed ε k g κ) 0 y ∧
      HasDerivAt y (response ε k g κ) 0 ∧ ∀ᶠ η in 𝓝 (0:ℝ), ∀ i, 0 < √k + y η i := by
  have hz : fixed ε k g κ 0 0 = 0 := by ext; simp [fixed,total]
  have ha : ContDiffAt ℝ ⊤ (D1.pack (fixed ε k g κ)) (0,0) := by
    refine ContDiffAt.prodMk (by fun_prop) (contDiffAt_pi.mpr fun i => ?_)
    simp only [fixed,total]
    fun_prop
  have hb (v : V) (h : HasDerivAt (fun t : ℝ => fixed ε k g κ 0 (t • v)) 0 0) : v = 0 := by
    have hy : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have hs := fixed_deriv hk ε g κ hy (hasDerivAt_const (0:ℝ) (0:ℝ)) (by simp) rfl
    have hi := hs.unique h
    apply kernel_zero hε hk hd
    funext i
    simpa using congrFun hi i
  obtain ⟨y,h⟩ := D1.local_root hz ha (D1.pack_inj ha hb)
  refine ⟨y,h,?_,eventually_all.mpr fun i => ?_⟩
  · have hy := h.2.1.differentiableAt.hasDerivAt
    have hs := fixed_deriv hk ε g κ hy (hasDerivAt_id' (0:ℝ)) h.1 rfl
    have hzero : HasDerivAt (fun t => fixed ε k g κ t (y t)) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:V)).congr_of_eventuallyEq h.2.2.2
    have he := hs.unique hzero
    have hv : deriv y 0 = response ε k g κ := by
      apply (solve hε hk hd hκ _).mp
      funext i
      exact (sub_eq_zero.mp (by simpa using congrFun he i)).symm
    rw [← hv]
    exact hy
  · have hi : ContinuousAt (fun t => √k + y t i) 0 :=
      continuousAt_const.add ((continuous_apply i).continuousAt.comp h.2.1.continuousAt)
    exact hi.eventually (lt_mem_nhds (by simp [h.1,hk]))

end TriOctagon.ScreenedTriad
