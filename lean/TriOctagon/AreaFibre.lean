module

public import TriOctagon.AxialChecks

/-! AX02. Classify exactly what the **area discrepancy** can distinguish
when the actual and predicted states have at least one nonzero area.
The additional snapshot fields, in particular S, are a separate test. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AreaFibre
open Native Readouts AxialLedger PassiveContract

@[ext] structure Frame where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def det (L : Frame) := L.a*L.d - L.b*L.c
def act (L : Frame) (z : ℂ) : ℂ :=
  ⟨L.a*z.re + L.b*z.im,L.c*z.re + L.d*z.im⟩
def action (L : Frame) (x : Tri) := fun i => act L (x i)
def fit (p q r s : ℂ) : Frame :=
  ⟨(r.re*q.im-s.re*p.im)/area p q,(p.re*s.re-q.re*r.re)/area p q,
   (r.im*q.im-s.im*p.im)/area p q,(p.re*s.im-q.re*r.im)/area p q⟩

theorem scale (L : Frame) (x : Tri) (i j : Site) :
    A (action L x) i j = det L * A x i j := by
  simp only [A,action,act,det,area]
  ring

theorem left_inverse (L : Frame) {p q : ℂ} (hpq : area p q ≠ 0) :
    fit p q (act L p) (act L q) = L := by
  apply Frame.ext <;> simp only [fit,act] <;> rw [div_eq_iff hpq] <;> unfold area <;> ring

theorem coordinates {p q z : ℂ} (hpq : area p q ≠ 0) (r s : ℂ) :
    act (fit p q r s) z =
      ((area z q / area p q : ℝ) : ℂ)*r + ((area p z / area p q : ℝ) : ℂ)*s := by
  apply Complex.ext <;> simp [fit,act] <;> field_simp <;> unfold area <;> ring

theorem self_coordinates {p q : ℂ} (hpq : area p q ≠ 0) (z : ℂ) :
    ((area z q / area p q : ℝ) : ℂ)*p + ((area p z / area p q : ℝ) : ℂ)*q = z := by
  let L : Frame := ⟨1,0,0,1⟩
  have e (v : ℂ) : act L v = v := by apply Complex.ext <;> simp [act,L]
  rw [← coordinates hpq,show fit p q p q = L by simpa only [e] using left_inverse L hpq,e]

variable {x y : Tri} {i j : Site}

theorem recover (hp : A x i j ≠ 0) (he : A y = A x) :
    action (fit (x i) (x j) (y i) (y j)) x = y := by
  have hq : area (y i) (y j) ≠ 0 := by change A y i j ≠ 0; rwa [he]
  have h (k l : Site) : area (x k) (x l) = area (y k) (y l) := congrFun (congrFun he.symm k) l
  funext k
  rw [action,coordinates (p:=x i) (q:=x j) hp,h,h,h,self_coordinates hq]

theorem same_area_iff (hp : A x i j ≠ 0) :
    A y = A x ↔ ∃! L, det L = 1 ∧ action L x = y := by
  let B := fun z : Tri => fit (x i) (x j) (z i) (z j)
  constructor
  · intro he
    have hf : action (B y) x = y := recover hp he
    have hd := scale (B y) x i j
    rw [hf,he] at hd
    refine ⟨B y,⟨mul_right_cancel₀ hp (hd.symm.trans (one_mul _).symm),hf⟩,?_⟩
    intro L hL
    rw [← hL.2]
    exact (left_inverse L (p:=x i) (q:=x j) hp).symm
  · rintro ⟨L,⟨h,rfl⟩,_⟩
    funext k l
    rw [scale,h,one_mul]

theorem discrepancy (ε g l : ℝ) (k : Wells 3) (p : Sample) (z : Tri)
    (hp : A (step ε g l k p.2) i j ≠ 0) :
    query ε g l k p (some (p.1+1,z)) = .supplied (forecast ε g l k p.2) 0 ↔
      ∃! L, det L = 1 ∧ action L (step ε g l k p.2) = z := by
  rw [supplied,exact_forecast,Report.supplied.injEq,and_iff_right rfl,sub_eq_zero,same_area_iff hp]

/-- The zero comparison need not even identify an individual channel
magnitude up to a finite bound. Shear that channel parallel to one axis. -/
theorem unbounded (hp : A x i j ≠ 0) (B : ℝ) :
    ∃ y, A y = A x ∧ B < ‖y i‖ ∧ S y i i ≠ S x i i ∧
      ∀ q : ℂ, ‖q‖ = 1 → y ≠ Symmetry.rotate q x := by
  let t := max B ‖x i‖ + 1
  have h : ∃ L : Frame, det L = 1 ∧ t ≤ ‖action L x i‖ := by
    by_cases hi : (x i).im = 0
    · have hn : (x i).re ≠ 0 := by
        intro he
        exact hp (by simp [A,area,he,hi])
      let L : Frame := ⟨1,0,(t - (x i).im)/(x i).re,1⟩
      refine ⟨L,by simp [L,det],?_⟩
      have he : (action L x i).im = t := by
        simp only [L,action,act,div_mul_cancel₀ _ hn,one_mul,sub_add_cancel]
      exact he ▸ Complex.im_le_norm (action L x i)
    · let L : Frame := ⟨1,(t - (x i).re)/(x i).im,0,1⟩
      refine ⟨L,by simp [L,det],?_⟩
      have he : (action L x i).re = t := by
        simp only [L,action,act,div_mul_cancel₀ _ hi,one_mul,add_sub_cancel]
      exact he ▸ Complex.re_le_norm (action L x i)
  obtain ⟨L,hL,ht⟩ := h
  have hl : ‖x i‖ < ‖action L x i‖ :=
    lt_of_lt_of_le ((le_max_right B _).trans_lt (lt_add_one _)) ht
  refine ⟨action L x,?_,lt_of_lt_of_le ((le_max_left B _).trans_lt (lt_add_one _)) ht,?_,?_⟩
  · funext a b
    rw [scale,hL,one_mul]
  · have he (w : Tri) : S w i i = ‖w i‖^2 := by
      simp [S,Complex.sq_norm,Complex.normSq_apply]
    rw [he,he]
    exact ne_of_gt (pow_lt_pow_left₀ hl (norm_nonneg _) (by decide))
  · intro q hq he
    rw [he,Symmetry.rotate,norm_mul,hq,one_mul] at hl
    exact (lt_irrefl _ hl)

/-- Degenerate fibre. A common complex line with real coefficients
also includes the identically zero state. -/
theorem null_iff : A x = 0 ↔ ∃ q : ℂ, ∃ c : Site → ℝ, ∀ j, x j = (c j : ℂ)*q := by
  constructor
  · intro he
    have hz (i j : Site) : (x i).re * (x j).im - (x j).re * (x i).im = 0 :=
      congrFun (congrFun he i) j
    by_cases h : ∃ i, (x i).re ≠ 0
    · obtain ⟨k,hk⟩ := h
      refine ⟨x k,fun j => (x j).re/(x k).re,fun j => ?_⟩
      apply Complex.ext <;> simp
      · exact (div_mul_cancel₀ _ hk).symm
      · field_simp
        linear_combination hz k j
    · have h (i : Site) : (x i).re = 0 := by by_contra hh; exact h ⟨i,hh⟩
      exact ⟨Complex.I,fun j => (x j).im,fun j => by apply Complex.ext <;> simp [h]⟩
  · rintro ⟨q,c,h⟩
    funext k l
    simp [A,area,h]
    ring

theorem axial_iff : A y = A x ↔ wx y = wx x ∧ wy y = wy x ∧ gamma y = gamma x := by
  constructor
  · intro h
    have ha : cA y = cA x := congrFun (congrFun h 1) 2
    have hb : cB y = cB x := congrFun (congrFun h 2) 0
    have hc : cC y = cC x := congrFun (congrFun h 0) 1
    simp [wx,wy,gamma,ha,hb,hc]
  · rintro ⟨h,k,l⟩
    have hc (i : Site) : AxialChecks.component y i = AxialChecks.component x i := by
      rw [← AxialChecks.rebuild,← AxialChecks.rebuild]
      simp only [AxialChecks.liftW,h,k,l]
    have hs : AxialChecks.skew y = AxialChecks.skew x := by
      funext i j; simp only [AxialChecks.skew,hc]
    have ha := AxialChecks.cross y
    rw [hs] at ha
    exact add_right_cancel (ha.trans (AxialChecks.cross x).symm)

end TriOctagon.AreaFibre
