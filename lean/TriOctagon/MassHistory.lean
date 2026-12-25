module

public import TriOctagon.MassTest

/-! GM01 INH-04. Compatibility tests for a proposed intensity calibration
on a sequence of positive SRG products. No update of SRG factors is assumed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.MassHistory
open Readouts MassShell MassTest

abbrev Shift := ℝ × ℝ × ℝ
def transform (p : Shift) (x : Four) := lift p.1 p.2.1 p.2.2 x
def Q (x : Four) := (group x).1 * (group x).2
def momentum (K c : ℝ) (x : Four) := K*(((group x).1 - (group x).2)/2)/c
def energy (K : ℝ) (x : Four) := K*(((group x).1 + (group x).2)/2)

variable {x y : Four} {K c a b m : ℝ}

theorem positive (hx : Pos x) : 0 < Q x := mul_pos (mul_pos (mul_pos hx.1 hx.2.1)
  hx.2.2.1) hx.2.2.2

theorem transform_fixed (p : Shift) (x : Four) : Q (transform p x) = Q x := by
  unfold Q transform
  rw [action]
  dsimp only
  rw [mul_mul_mul_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- The three logarithmic ratios determine the fourth factor once Q is fixed. -/
theorem same_product (hx : Pos x) (hy : Pos y) :
    Q x = Q y ↔ ∃! p : Shift, transform p x = y := by
  constructor
  · intro he
    let s := Real.log (y.1/x.1)
    let t := Real.log (y.2.1/x.2.1)
    let u := Real.log (y.2.2.1/x.2.2.1)
    have h₁ : Real.exp s*x.1 = y.1 := by
      unfold s
      rw [Real.exp_log (div_pos hy.1 hx.1),div_mul_cancel₀ _ hx.1.ne']
    have h₂ : Real.exp t*x.2.1 = y.2.1 := by
      unfold t
      rw [Real.exp_log (div_pos hy.2.1 hx.2.1),div_mul_cancel₀ _ hx.2.1.ne']
    have h₃ : Real.exp u*x.2.2.1 = y.2.2.1 := by
      unfold u
      rw [Real.exp_log (div_pos hy.2.2.1 hx.2.2.1),div_mul_cancel₀ _ hx.2.2.1.ne']
    refine ⟨(s,t,u),?_,?_⟩
    · have hh := (transform_fixed (s,t,u) x).trans he
      simp only [Q,group,transform,lift,h₁,h₂,h₃] at hh ⊢
      rw [mul_left_cancel₀ (mul_pos (mul_pos hy.1 hy.2.1) hy.2.2.1).ne' hh]
    · rintro ⟨v,w,z⟩ H
      exact Prod.ext (Real.exp_injective (mul_right_cancel₀ hx.1.ne'
        ((congrArg Prod.fst H).trans h₁.symm))) (Prod.ext
          (Real.exp_injective (mul_right_cancel₀ hx.2.1.ne'
            ((congrArg (fun p : Four => p.2.1) H).trans h₂.symm)))
          (Real.exp_injective (mul_right_cancel₀ hx.2.2.1.ne'
            ((congrArg (fun p : Four => p.2.2.1) H).trans h₃.symm))))
  · rintro ⟨p,rfl,_⟩
    exact (transform_fixed p x).symm

theorem same_shell (hk : 0 < K) (hc : 0 < c) (hx : Pos x) (hy : Pos y) :
    shellValue K c x = shellValue K c y ↔ ∃! p : Shift, transform p x = y := by
  rw [← same_product hx hy]
  change mass (Q x) K c = mass (Q y) K c ↔ _
  constructor
  · intro he
    exact (Accounting.product_for_mass hk hc (correspondence (positive hx) hk hc).1).unique
      ⟨positive hx,rfl⟩ ⟨positive hy,he.symm⟩
  · intro he; rw [he]

/-- Every real collinear momentum can accompany the very same positive mass. -/
theorem prescribe (hk : 0 < K) (hc : 0 < c) (hm : 0 < m) (p : ℝ) :
    ∃ x : Four, Pos x ∧ shellValue K c x = m ∧ momentum K c x = p ∧
      0 < energy K x ∧ energy K x ^ 2 - c^2 * momentum K c x ^ 2 = m^2 * c^4 := by
  obtain ⟨hq,he⟩ := fits hk hc hm
  let e := √(m^2*c^4 + c^2*p^2)
  have hp : 0 < e := by unfold e; positivity
  have hv : e^2-c^2*p^2 = m^2*c^4 := by
    unfold e
    rw [Real.sq_sqrt (by positivity),add_sub_cancel_right]
  have hh : |c*p| < e := strict (by positivity : 0 < m^2*c^4) hp (by rw [mul_pow]; exact hv)
  let A := (e + c*p)/K
  let B := (e - c*p)/K
  have ha : 0 < A := div_pos (by linarith [(abs_lt.mp hh).1]) hk
  have hb : 0 < B := div_pos (by linarith [(abs_lt.mp hh).2]) hk
  let z : Four := (A,1,1,B)
  have hg : group z = (A,B) := by simp [group,z]
  have hz : Q z = product K c m := by
    rw [Q,hg]
    dsimp only [A,B,product]
    field_simp
    linear_combination hv
  have hi : momentum K c z = p := by
    rw [momentum,hg]
    dsimp only [A,B]
    field_simp
    ring
  have hr : energy K z = e := by
    rw [energy,hg]
    dsimp only [A,B]
    field_simp
    ring
  refine ⟨z,⟨ha,one_pos,one_pos,hb⟩,?_,hi,hr.symm ▸ hp,?_⟩
  · change mass (Q z) K c = m
    rw [hz,he]
  · rw [hr,hi,hv]

def Fits (K c b a : ℝ) (z : ℕ → Triad) (f : ℕ → Four) :=
  ∀ n, Pos (f n) ∧ shellValue K c (f n) = b + a * intensity (z n)
def OneOrbit (f : ℕ → Four) := ∀ n, ∃! p : Shift, transform p (f n) = f (n+1)

theorem trajectory (hk : 0 < K) (hc : 0 < c) (ha : 0 < a) {z : ℕ → Triad} {f : ℕ → Four}
    (hf : Fits K c b a z f) :
    OneOrbit f ↔ ∀ n, intensity (z (n+1)) = intensity (z n) := by
  unfold OneOrbit
  refine forall_congr' fun n => ?_
  rw [← same_shell hk hc (hf n).1 (hf (n+1)).1,(hf n).2,(hf (n+1)).2,
    add_right_inj,mul_right_inj' ha.ne']
  exact eq_comm

def Budget (ε g : ℝ) (k : Native.Wells 3) (z : Triad) :=
  2 * ε * onsite k z - 2 * g * spread z + intensity (Native.pre ε g k z - z)

theorem native_criterion (hk : 0 < K) (hc : 0 < c) (ha : 0 < a) {z : ℕ → Triad}
    {ε g l : ℝ} {k : Native.Wells 3} (hz : ∀ n, z (n+1) = Native.step ε g l k (z n))
    (hm : ∀ n, 0 < b + a * intensity (z n)) (p : ℕ → ℝ) :
    (∃ f : ℕ → Four, Fits K c b a z f ∧ OneOrbit f ∧ ∀ n, momentum K c (f n) = p n) ↔
      ∀ n, Budget ε g k (z n) = 0 := by
  have hb : (∀ n, intensity (z (n+1)) = intensity (z n)) ↔ ∀ n, Budget ε g k (z n) = 0 := by
    refine forall_congr' fun n => ?_
    rw [hz,← sub_eq_zero,intensity_budget]
    rfl
  rw [← hb]
  constructor
  · rintro ⟨f,hf,hg,_⟩
    exact (trajectory hk hc ha hf).mp hg
  · intro h
    choose f hf he hp _ using fun n => prescribe hk hc (hm n) (p n)
    have H : Fits K c b a z f := fun n => ⟨hf n,he n⟩
    exact ⟨f,H,(trajectory hk hc ha H).mpr h,hp⟩

/-- No choice of momenta or of the hidden two-dimensional factor split
rescues a single orbit for a history beginning with this native example. -/
theorem incompatible (hk : 0 < K) (hc : 0 < c) (ha : 0 < a) (b l : ℝ) {z : ℕ → Triad}
    (hz : z 0 = fun _ => 1)
    (hn : z 1 = Native.step (1/10) (1/60) l npcWells (z 0)) :
    ¬ ∃ f : ℕ → Four, Fits K c b a z f ∧ OneOrbit f := by
  rintro ⟨f,hf,ho⟩
  have ht := (trajectory hk hc ha hf).mp ho 0
  rw [hn,hz] at ht
  linarith [intensity_drift l]

end TriOctagon.MassHistory
