module

public import TriOctagon.Benchmark

/-!
# GM02 §5.4. Identical preparations under symmetric feedback

The scalar work here is the gain correction per unit load. The explicit
quadratic bound is valid throughout each certified segment from zero.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Ordering
open GravityBox FourierBox Benchmark Benchmark.Pose

theorem equal_branch {P : ℝ → ℝ → Prop} {x y : ℝ}
    (hsym : ∀ a b, P a b → P b a) (hxy : P x y)
    (hu : ∀ a b, P a b → (a,b) = (x,y)) : x = y :=
  (congrArg Prod.fst (hu y x (hsym x y hxy))).symm

theorem split_work {L₁ L₂ s U₀ U₁ : ℝ} (hs : 0 < s)
    (h : U₁-U₀ = s*L₁+s*L₂) (he : L₁ = L₂) :
    L₁ = (U₁-U₀)/(2*s) ∧ L₂ = (U₁-U₀)/(2*s) := by
  rw [h,he]
  constructor <;> field_simp <;> ring

/-- If s-1+ηL(s) vanishes, use the certified bounds on the box between s and 1. -/
theorem first_order {L : ℝ → ℝ} {s η B K : ℝ} (hη : 0 ≤ η) (hk : 0 ≤ K)
    (root : s-1+η*L s = 0) (hB : |L s| ≤ B) (hK : |L s - L 1| ≤ K*|s-1|) :
    |s-(1-η*L 1)| ≤ B*K*η^2 := by
  have hd : |s-1| ≤ η*B := by
    rw [show s-1 = -(η*L s) by linarith,abs_neg,abs_mul,abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left hB hη
  rw [show s-(1-η*L 1) = -(η*(L s-L 1)) by linarith,abs_neg,abs_mul,abs_of_nonneg hη]
  exact (mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hd hk)) hη).trans_eq
    (by ring)

theorem first_order_work {U : ℝ → ℝ} {s η S B K : ℝ} (hη : 0 ≤ η) (hk : 0 ≤ K)
    (root : s-1+η*((U s-U 0)/(4*S*s)) = 0)
    (hB : |(U s-U 0)/(4*S*s)| ≤ B)
    (hK : |(U s-U 0)/(4*S*s) - (U 1-U 0)/(4*S)| ≤ K*|s-1|) :
    |s - (1 - η*(U 1-U 0)/(4*S))| ≤ B*K*η^2 := by
  simpa only [mul_one, mul_div_assoc] using
    (first_order (L := fun x => (U x-U 0)/(4*S*x)) hη hk root hB (by simpa using hK))

theorem gravity_order {γ ζ s : ℝ} (h : GravityBox.Range γ ζ) (hg : 0 < γ)
    (hs : s ∈ box) (root : cubic γ ζ s = 0) : 1 < s := by
  have hp : 0 < s := by linarith [hs.1]
  have hz := h.positive
  rw [cubic, sub_eq_zero] at root
  exact sub_pos.mp ((show 0 < γ*s*(1+ζ*s^2) by positivity).trans_eq root.symm)

theorem gravity_leading {γ ζ s : ℝ} (h : GravityBox.Range γ ζ)
    (hs : s ∈ box) (root : cubic γ ζ s = 0) :
    |s-(1+γ*(1+ζ))| ≤ 4*γ^2 := by
  have hp : 0 < s := by linarith [hs.1]
  have hz := h.positive
  have hb : 1+ζ*s^2 ≤ 4/3 := by
    have hh := pow_le_pow_left₀ hp.le hs.2 2
    linarith [mul_le_mul h.bound hh (sq_nonneg _) (by norm_num)]
  have hq : 1+ζ*(s^2+s+1) ≤ 2 := by
    have hh := pow_le_pow_left₀ hp.le hs.2 2
    linarith [mul_le_mul h.bound (show s^2+s+1 ≤ 5 by linarith [hs.2])
      (by positivity) (by norm_num)]
  have h' := first_order (L := fun x => -(x*(1+ζ*x^2))) (s := s) (B := 2) (K := 2)
    h.low (by norm_num) (by unfold cubic at root; linarith)
    (by rw [abs_neg,abs_of_pos (by positivity : 0 < s*(1+ζ*s^2))]
        linarith [mul_le_mul hs.2 hb (by positivity) (by norm_num)]) (by
      rw [show -(s*(1+ζ*s^2)) - -(1*(1+ζ*1^2)) = -((1+ζ*(s^2+s+1))*(s-1)) by ring,
        abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1+ζ*(s^2+s+1))]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _))
  rw [show (1:ℝ) + γ*(1+ζ) = 1-γ*(-(1*(1+ζ*1^2))) by ring,
    show (4:ℝ) = 2*2 by norm_num]
  exact h'

theorem fourier_leading {a b i j s t : ℝ} (hr : FourierBox.Range a b i j)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ box)
    (root : FourierBox.residual (coeff (t*a) (t*b) i j) s s = 0) :
    |s - (1 - t * Spatial.change a b i j 1 / 4)| ≤ (37/240)*(73/2880)*t^2 := by
  let L := fun x => work (coeff a b i j) x x / 2
  have hw : s-1+t*L s = 0 := by
    rw [← root]
    unfold L FourierBox.residual work coeff
    ring
  have hb : |L s| ≤ 37/240 := by
    unfold L
    rw [abs_div]
    norm_num
    linarith [work_bound (limits hr) hs hs]
  have h₁ : (1:ℝ) ∈ box := by norm_num [box]
  have h₂ : |L s-L 1| ≤ 73/2880*|s-1| := by
    rw [show L s-L 1 = -((1-L s)-(1-L 1)) by ring,abs_neg]
    exact Spatial.contraction hr hs hs h₁ h₁ le_rfl le_rfl
  have he : Spatial.change a b i j 1 = 4*L 1 := by
    have hf := Spatial.scalar a b i j 1
    rw [FourierBox.residual] at hf
    unfold L
    linarith
  rw [he,show t*(4*L 1)/4 = t*L 1 by ring]
  exact first_order ht.1 (by norm_num) hw hb h₂

theorem angular_gap {a b s : ℝ} (hb : 0 < b) (hs : s ∈ box) :
    let d (p : Pose) := Spatial.change a b (n p 0) (n p 1) s
    d transverse - d parallel = 3*b*(proj s)^2 / moment 1 ∧ 0 < d transverse - d parallel := by
  have h (p : Pose) : Spatial.change a b (n p 0) (n p 1) s = a*grav s+b*mag p s := by
    rw [Spatial.change,pair,pair, ← direction, grav,show mass 0 = 3 by simp [mass],
      show X 0 = 0 by simp [X],show Y 0 = 0 by simp [Y]]
    ring
  have hp : 0 < s := by linarith [hs.1]
  have hy : 0 < Y s := by unfold Y vy cy; nlinarith [hs.2]
  have hv : 0 < Y 1 := by norm_num [Y,vy,cy]
  have hm : 0 < moment 1 := by rw [values.2.1]; norm_num
  have hw : 0 < proj s := by unfold proj; positivity
  dsimp only
  rw [h,h,mag,mag]
  refine ⟨by ring, ?_⟩
  exact (show 0 < 3*b*(proj s)^2/moment 1 by positivity).trans_eq (by ring)

def f (a b : ℝ) (p : Pose) (s : ℝ) :=
  FourierBox.residual (coeff a b (n p 0) (n p 1)) s s

theorem response_order {a b x y : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/4))
    (hb : b ∈ Set.Ioc (0:ℝ) 1000000) (hx : x ∈ box) (hy : y ∈ box)
    (h₁ : f a b parallel x = 0) (h₂ : f a b transverse y = 0) :
    y < x ∧ y < 1 := by
  have hr (p : Pose) := Spatial.coverage ha (Set.mem_Icc_of_Ioc hb) (unit p)
  have hm : StrictMonoOn (f a b transverse) box := strict (limits (hr transverse))
  have h₃ : 0 < f a b transverse x := by
    have hp := (angular_gap (a := a) hb.1 hx).2
    have he (p : Pose) : 4*x*f a b p x =
        4*x*(x-1) + Spatial.change a b (n p 0) (n p 1) x := Spatial.scalar _ _ _ _ _
    apply pos_of_mul_pos_right (a := 4*x) _ (by linarith [hx.1])
    linarith [he parallel, he transverse, congrArg (fun z => 4*x*z) h₁]
  have h₄ : 0 < Spatial.change a b (n transverse 0) (n transverse 1) 1 := by
    have he : Spatial.change a b (n transverse 0) (n transverse 1) 1 =
        a*grav 1+b*moment 1 := by
      change _ = a*grav 1+b*mag transverse 1
      rw [Spatial.change,pair,pair, ← direction, grav,show mass 0 = 3 by simp [mass],
        show X 0 = 0 by simp [X],show Y 0 = 0 by simp [Y]]
      ring
    rw [he,values.2.1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.1 (gravity_sign (by norm_num [box])).le)
      (mul_pos hb.1 (by norm_num))
  exact ⟨(hm.lt_iff_lt hy hx).mp (h₂.trans_lt h₃),
    (Spatial.sign (hr transverse) hy h₂).2.1.mpr h₄⟩

end TriOctagon.Ordering
