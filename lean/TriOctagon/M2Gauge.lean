module

public import TriOctagon.M2Sync
public import TriOctagon.M2Linear

/-! Coefficients through the native positive-host gauge. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open scoped ComplexConjugate

variable {x : U}

theorem fits_dot {f : ℝ → U} {p : Site → FlipJet.Odd} (y : R)
    (h : ∀ i, Fits x (fun t => f t i) (p i)) :
    Fits x (fun t => BranchChart.dot (fun i => val x (y i)) (f t))
      ⟨dot y (fun i => (p i).lin),dot y (fun i => (p i).cub)⟩ :=
  O3.add (O3.add (O3.scale (h 0) _) (O3.scale (h 1) _)) (O3.scale (h 2) _)

def center (x : U) (v : R) (t : ℝ) := Alternating.anchor (model x) (synced x v t)

theorem center_real (h : Host x) (fx : Mu x x = x) (v : R) :
    E2 (fun t => (center x v t).re) (val x (dot u u)) (val x (dot u (real₂ v))) := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  have H (i : Site) := (sync_jet h fx v i).1.scale (x i)
  have hU : (model x).u = x := rfl
  simp only [center,Alternating.anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
    Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton,hU,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← add_assoc]
  exact ((H 0).add (H 1)).add (H 2)

theorem positive_anchor (h : Host x) : 0 < val x (dot u u) := by
  have h₀ := pos h 0
  have h₁ := pos h 1
  have h₂ := pos h 2
  simp only [dot,sum,u,val_add,val_mul,val_coord]
  positivity

theorem center_arg (h : Host x) (fx : Mu x x = x) (v : R) :
    Fits x (fun t => (center x v t).arg) (gauge v) := by
  have hi := fits_dot (x:=x) (f:=fun t i => (synced x v t i).im) (p:=imag v) u
    (fun i => (sync_jet h fx v i).2)
  apply Fits.arg (z:=center x v) (center_real h fx v) _ (positive_anchor h)
  simp only [center,BranchChart.on_plane]
  exact hi

theorem regular (h : Host x) (fx : Mu x x = x) (v : R) :
    ∀ᶠ t in 𝓝 (0:ℝ), Alternating.regular (model x) (curve x v t) ∧ 0 < (center x v t).re := by
  refine Eventually.and (eventually_all.mpr fun i => ?_)
    ((center_real h fx v).limit.eventually (lt_mem_nhds (positive_anchor h)))
  filter_upwards [(pre_jet fx v i).1.limit.eventually (lt_mem_nhds (pos h i))] with t ht
  change stage x v t i ≠ 0
  exact fun hz => ht.ne' (congrArg Complex.re hz)

def result (x : U) (v : R) (t : ℝ) := Alternating.quotient (model x) (curve x v t)

theorem resolve {v : R} {t : ℝ} (hc : 0 < (center x v t).re) (i : Site) :
    (result x v t i).re = (synced x v t i).re*Real.cos (center x v t).arg +
      (synced x v t i).im*Real.sin (center x v t).arg ∧
    (result x v t i).im = (synced x v t i).im*Real.cos (center x v t).arg -
      Real.sin (center x v t).arg*(synced x v t i).re := by
  have hz : center x v t ≠ 0 := fun he => hc.ne' (congrArg Complex.re he)
  have hg : result x v t i =
      conj (center x v t / (‖center x v t‖ : ℂ)) * synced x v t i := rfl
  rw [hg,Complex.cos_arg hz,Complex.sin_arg]
  constructor <;> simp [div_eq_mul_inv,← Complex.ofReal_inv] <;> ring

theorem gauge_jet (h : Host x) (fx : Mu x x = x) (v : R) (i : Site) :
    E2 (fun t => (result x v t i).re) (x i) (val x (gaugedReal₂ v i)) ∧
    Fits x (fun t => (result x v t i).im) (gaugedImag v i) := by
  obtain ⟨hr,hi⟩ := sync_jet h fx v i
  have phase := center_arg h fx v
  have re := (hr.mul phase.cos).add (O3.mulOdd hi phase.sin)
  rw [mul_one,mul_one,add_zero] at re
  have co : E2 (fun t => Real.cos (center x v t).arg) (val x 1) (val x (gauge v).cos₂) := by
    rw [val_one]
    exact phase.cos
  have im' := (hi.mulEven (a:=1) (b:=(gauge v).cos₂) co).diff
    (phase.sin.mulEven (a:=u i) (b:=real₂ v i) hr)
  constructor
  · apply re.congr
    filter_upwards [regular h fx v] with t ht using (resolve ht.2 i).1.symm
  · apply O3.congr im'
    filter_upwards [regular h fx v] with t ht using (resolve ht.2 i).2.symm

def response (x : U) (v : R) (t : ℝ) :=
  BranchChart.dot (fun i => val x (η i)) (fun i => (result x v t i).im)

theorem response_jet (h : Host x) (fx : Mu x x = x) (v : R) :
    O3 (response x v) (-1) (val x (projected v)) := by
  rw [← linear_projection h v]
  exact fits_dot (x:=x) (f:=fun t i => (result x v t i).im) (p:=gaugedImag v) η
    (fun i => (gauge_jet h fx v i).2)

end TriOctagon.M2Series
