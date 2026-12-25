module

public import TriOctagon.Response
public import TriOctagon.Native
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FunProp

/-! NRG §10. Root classification of the supplied six-ring linear response.
We factor over ℂ so an identity also excludes any missing roots. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Response
open scoped ComplexConjugate

def ThreeReal (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, f x = (x-a)*(x-b)*(x-c)

def Pair (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < c ∧ ∀ x, f x = (x-a)*((x-b)^2+c^2)

theorem conjugate_factors (a b c : ℝ) (hc : 0 < c) :
    let z := (b:ℂ)+(c:ℂ)*Complex.I
    z.im > 0 ∧ (conj z).im < 0 ∧
    ∀ x : ℂ, (x-a)*((x-b)^2+(c:ℂ)^2) = (x-a)*(x-z)*(x-conj z) := by
  intro z
  refine ⟨by simpa [z], by simpa [z], fun x => ?_⟩
  simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination (x-a)*(c:ℂ)^2 * Complex.I_sq

private theorem positive_end (t b d m : ℝ)
    (hm : 1 + |t| + |b| + |d| ≤ m) : 0 < cubic t b d m := by
  have h1 : 1 ≤ m := by linarith [abs_nonneg t,abs_nonneg b,abs_nonneg d]
  have h2 : 0 ≤ m-t := by linarith [le_abs_self t,abs_nonneg b,abs_nonneg d]
  have h3 : 1+|d| ≤ m*(m-t)+b := by
    nlinarith [le_abs_self t,neg_le_abs b,mul_nonneg (sub_nonneg.mpr h1) h2]
  have h4 : 0 ≤ m*(m-t)+b := by linarith [abs_nonneg d]
  unfold cubic
  linarith [mul_nonneg (sub_nonneg.mpr h1) h4,le_abs_self d]

theorem real_root (t b d : ℝ) : ∃ r, cubic t b d r = 0 := by
  let m := 1 + |t| + |b| + |d|
  have hm : 0 < m := by unfold m; positivity
  have hp := positive_end t b d m le_rfl
  have hn := positive_end (-t) b (-d) m (by simp [m])
  have he : cubic t b d (-m) = -cubic (-t) b (-d) m := by unfold cubic; ring
  have hc : Continuous (cubic t b d) := by unfold cubic; fun_prop
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (by linarith : -m ≤ m)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic t b d (-m)) (cubic t b d m) from
      ⟨by linarith,hp.le⟩)
  exact ⟨r,hr⟩

theorem split_cubic (t b d : ℝ) :
    ∃ r u v : ℝ, discriminant t b d = 4*v*((r-u)^2-v)^2 ∧
      ∀ x, cubic t b d x = (x-r)*((x-u)^2-v) := by
  obtain ⟨r,hr⟩ := real_root t b d
  let u := (t-r)/2
  let v := u^2 + 2*r*u - b
  have hd : d = r*(u^2-v) := by unfold v u; unfold cubic at hr; linarith
  refine ⟨r,u,v,?_,?_⟩
  · rw [hd]
    unfold discriminant v u
    ring
  · intro x
    rw [hd]
    unfold cubic v u
    ring

theorem positive_roots {t b d : ℝ} (h : 0 < discriminant t b d) :
    ThreeReal (cubic t b d) := by
  obtain ⟨r,u,v,hd,he⟩ := split_cubic t b d
  rw [hd] at h
  have hv : 0 < v := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (show 4*v ≤ 0 by linarith) (sq_nonneg _))) h
  have hne : (r-u)^2 ≠ v := by intro e; rw [e] at h; simp at h
  have hs := Real.sq_sqrt hv.le
  refine ⟨r,u+Real.sqrt v,u-Real.sqrt v,?_,?_,?_,?_⟩
  · intro hr; apply hne; rw [hr,add_sub_cancel_left,hs]
  · intro hr; apply hne; rw [hr]; linarith
  · linarith [Real.sqrt_pos.mpr hv]
  · intro x
    rw [he]
    linear_combination (x-r)*hs

theorem negative_roots {t b d : ℝ} (h : discriminant t b d < 0) :
    Pair (cubic t b d) := by
  obtain ⟨r,u,v,hd,he⟩ := split_cubic t b d
  rw [hd] at h
  have hv : 0 < -v := by
    by_contra! hn
    have hv' : 0 ≤ v := by linarith
    exact (not_lt_of_ge (by positivity : 0 ≤ 4*v*((r-u)^2-v)^2)) h
  refine ⟨r,u,Real.sqrt (-v),Real.sqrt_pos.mpr hv,fun x => ?_⟩
  rw [he,Real.sq_sqrt hv.le,← sub_eq_add_neg]

theorem actual_discriminant (t u : ℝ) :
    let d := u * t^4
    discriminant (-3*d/2) (-3*d*(8*t^4+d*(10*t^4+t^2-3))/16)
      (d^2*t^4*(4*d+3)*(9-t^2)/16) = t^24 * disc (t^2) u := by
  unfold disc traceCoeff middle constantCoeff discriminant
  dsimp only
  ring

/-- A certified two-sided window in δ = u τ⁴, with the defect at zero. -/
theorem unfolding {t u : ℝ} (ht : t ≠ 0) (hr : t^2 ≤ 1/400)
    (hu : u ∈ Set.Icc (-1:ℝ) (1/2)) :
    (u < 0 → Pair (characteristic (block t (u*t^4)))) ∧
    (u = 0 → (∀ v, block t (u*t^4) (block t (u*t^4) v) = (0,0,0)) ∧
      block t (u*t^4) (0,1,0) ≠ (0,0,0)) ∧
    (0 < u → ThreeReal (characteristic (block t (u*t^4)))) := by
  have hv : RadiusRange (t^2) := ⟨sq_nonneg _,hr⟩
  obtain ⟨c,⟨hc,hz⟩,_⟩ := unique_crossing hv
  have hw := sign_window hv hc hz (show u ∈ Set.Icc (-1:ℝ) 1 from
    ⟨hu.1,by linarith [hu.2]⟩)
  have hd := actual_discriminant t u
  dsimp only at hd
  have hp : 0 < t^24 := by positivity
  have he := funext (characteristic_formula t (u*t^4))
  rw [he]
  refine ⟨fun h => negative_roots ?_,fun h => ?_,fun h => positive_roots ?_⟩
  · rw [hd]; exact mul_neg_of_pos_of_neg hp (hw.1.mpr (Or.inl h))
  · rw [h,zero_mul]; exact ⟨square_zero t,nonzero_response ht⟩
  · rw [hd]; exact mul_pos hp (hw.2.2.mpr ⟨h,hu.2.trans_lt hc.1⟩)

/-- Exact coordinates for the length-two Jordan chain and the remaining line. -/
def toBlock (t : ℝ) (v : Vec) : Vec := (v.2.2,coefficient t v,v.1-v.2.2)
def fromBlock (t : ℝ) (v : Vec) : Vec :=
  (v.1+v.2.2,-v.1+2*v.2.1/t^2-(1+t)*v.2.2/2,v.1)

theorem jordan {t : ℝ} (ht : t ≠ 0) (v : Vec) :
    toBlock t (fromBlock t v) = v ∧ fromBlock t (toBlock t v) = v ∧
    toBlock t (block t 0 v) = ((toBlock t v).2.1,0,0) := by
  rw [rank_one_formula]
  simp only [toBlock,fromBlock,coefficient,line,Prod.ext_iff]
  constructor
  · exact ⟨trivial,by field_simp; ring,by ring⟩
  · exact ⟨⟨by ring,by field_simp; ring,trivial⟩,trivial,by ring,by ring⟩

def background (t : ℝ) (j : ZMod 3) : ℝ :=
  if j = 0 then 1-t else if j = 1 then 1 else 1+t

def profile (t : ℝ) : Native.State 3 := fun j => background t j
def wells (t : ℝ) : Native.Wells 3 := fun j =>
  let r := background t
  r j ^ 2 - 20*g t * (r (j-1) + r (j+1) - 2*r j) / r j

theorem background_pos {t : ℝ} (ht : |t| < 1) (j : ZMod 3) : 0 < background t j := by
  obtain ⟨ha,hb⟩ := abs_lt.mp ht
  unfold background
  split_ifs <;> linarith

theorem fixed_background {t : ℝ} (ht : |t| < 1) (l : ℝ) :
    Native.step (1/20) (g t) l (wells t) (profile t) = profile t := by
  have hp : Native.pre (1/20) (g t) (wells t) (profile t) = profile t := by
    funext j
    have hn : (background t j:ℂ) ≠ 0 := by exact_mod_cast (background_pos ht j).ne'
    simp only [Native.pre,profile,wells,Native.lap,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (background_pos ht j)]
    push_cast
    field_simp
    ring
  have ha (j : ZMod 3) : (profile t j).arg = 0 :=
    Complex.arg_ofReal_of_nonneg (background_pos ht j).le
  rw [Native.step,hp]
  funext i
  simp [Native.sync,Native.kick,Native.pair,ha]

end TriOctagon.Response
