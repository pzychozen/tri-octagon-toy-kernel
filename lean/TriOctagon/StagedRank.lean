module

public import TriOctagon.Arc
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Instantaneous ranks of intensity and chirality in six real coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StagedRank
open Shell Module
abbrev State := Point × Point
abbrev Record := ℝ × Point

def I (x : State) := dot x.1 x.1+dot x.2 x.2
def χ (x : State) := cross x.1 x.2
def chiSq (x : State) := dot (χ x) (χ x)
def defect (x : State) := I x ^ 2-4*chiSq x

def G (x : State) : State →ₗ[ℝ] Point where
  toFun v := cross v.1 x.2 + cross x.1 v.2
  map_add' v w := by simp [cross,Prod.ext_iff]; constructor <;> first | ring1 | constructor <;> ring
  map_smul' t v := by simp [cross,Prod.ext_iff]; constructor <;> first | ring1 | constructor <;> ring

def D (x : State) (k : ℝ) : State →ₗ[ℝ] Record where
  toFun v := (2*k*(dot x.1 v.1+dot x.2 v.2),G x v)
  map_add' v w := by simp [dot]; ring
  map_smul' t v := by simp [dot]; ring

theorem defect_eq (x : State) :
    defect x = (dot x.1 x.1-dot x.2 x.2)^2+4*dot x.1 x.2^2 := by
  simp [defect,I,chiSq,χ,cross,dot]
  ring

theorem dot_pos {v : Point} (hv : v ≠ 0) : 0 < dot v v := by
  unfold dot
  by_contra! h
  apply hv
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith [sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]

theorem rank_split (x : State) (k : ℝ) :
    finrank ℝ (D x k).range = finrank ℝ (G x).range +
      finrank ℝ ((D x k).range ⊓ (LinearMap.snd ℝ ℝ Point).ker : Submodule ℝ Record) := by
  let s := (D x k).range
  let f := LinearMap.snd ℝ ℝ Point
  have h := (f.comp s.subtype).finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq s,LinearMap.ker_comp,Submodule.map_comap_eq,
    Submodule.range_subtype,LinearMap.range_comp,Submodule.range_subtype] at h
  unfold s at h
  rw [← LinearMap.range_comp] at h
  exact h.symm

theorem cross_solution {v z : Point} (hv : v ≠ 0) (hz : dot v z = 0) :
    ∃ u : Point, cross u v = z := by
  have he : cross (cross v z) v = dot v v • z - dot v z • v := by
    simp [cross,dot,Prod.ext_iff]
    exact ⟨by ring,by ring,by ring⟩
  have hd := (dot_pos hv).ne'
  refine ⟨(dot v v)⁻¹ • cross v z,?_⟩
  have hh (a : ℝ) (w : Point) : cross (a • w) v = a • cross w v := by
    simp [cross,Prod.ext_iff]
    exact ⟨by ring,by ring,by ring⟩
  rw [hh,he,hz,zero_smul,sub_zero,inv_smul_smul₀ hd]

theorem independent {x : State} (hc : χ x ≠ 0) : finrank ℝ (G x).range = 3 := by
  have hn : x.2 ≠ 0 := by intro h; apply hc; simp [χ,h,cross]
  have hp : chiSq x ≠ 0 := (dot_pos hc).ne'
  suffices (G x).range = ⊤ by rw [this,finrank_top]; simp [Point,finrank_prod]
  apply LinearMap.range_eq_top.mpr
  intro z
  let t := -dot x.2 z / chiSq x
  let w := t • χ x
  have he : dot x.2 (z-cross x.1 w) = 0 := by
    have h : dot x.2 (z-cross x.1 w) = dot x.2 z + t * chiSq x := by
      unfold w
      simp [dot,cross,chiSq,χ]
      ring
    rw [h,show t * chiSq x = -dot x.2 z from div_mul_cancel₀ _ hp,add_neg_cancel]
  obtain ⟨u,hu⟩ := cross_solution hn he
  exact ⟨(u,w),by change cross u x.2 + cross x.1 w = z; rw [hu,sub_add_cancel]⟩

def pairing (v : Point) : Point →ₗ[ℝ] ℝ where
  toFun w := dot v w
  map_add' x y := by simp [dot]; ring
  map_smul' t w := by simp [dot]; ring

theorem plane_rank {v : Point} (hv : v ≠ 0) : finrank ℝ (pairing v).ker = 2 := by
  have hs : (pairing v).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨(t/dot v v) • v,?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ _ (dot_pos hv).ne'
  have h := (pairing v).finrank_range_add_finrank_ker
  rw [hs,finrank_top] at h
  simp [Point,finrank_prod] at h
  exact Nat.add_left_cancel h

theorem collinear {x : State} (hc : χ x = 0) (hx : x ≠ 0) :
    finrank ℝ (G x).range = 2 := by
  by_cases hy : x.2 = 0
  · have hn : x.1 ≠ 0 := by intro h; exact hx (Prod.ext h hy)
    have he : (G x).range = (pairing x.1).ker := by
      ext z
      rw [LinearMap.mem_range,LinearMap.mem_ker]
      constructor
      · rintro ⟨v,rfl⟩
        change dot x.1 (cross v.1 x.2 + cross x.1 v.2) = 0
        simp [hy,cross,dot]; ring
      · intro hh
        obtain ⟨u,hu⟩ := cross_solution hn (show dot x.1 z = 0 from hh)
        refine ⟨(0,-u),?_⟩
        change cross 0 x.2 + cross x.1 (-u) = z
        rw [← hu]
        simp [cross,Prod.ext_iff]; grind
    rw [he,plane_rank hn]
  have he : (G x).range = (pairing x.2).ker := by
    ext z
    rw [LinearMap.mem_range,LinearMap.mem_ker]
    constructor
    · rintro ⟨v,rfl⟩
      change dot x.2 (cross v.1 x.2 + cross x.1 v.2) = 0
      have hh : dot x.2 (cross v.1 x.2 + cross x.1 v.2) = -dot (χ x) v.2 := by
        simp [χ,cross,dot]; ring
      rw [hh,hc]
      simp [dot]
    · intro hh
      obtain ⟨u,hu⟩ := cross_solution hy (show dot x.2 z = 0 from hh)
      refine ⟨(u,0),?_⟩
      change cross u x.2 + cross x.1 0 = z
      rw [hu]
      simp [cross]
  rw [he,plane_rank hy]

theorem scalar_direction {x : State} (hd : 0 < defect x) {k : ℝ} (hk : k ≠ 0) :
    ∃ v : State, (D x k v).1 ≠ 0 ∧ (D x k v).2 = 0 := by
  by_cases h : dot x.1 x.1 = dot x.2 x.2
  · have he : dot x.1 x.2 ≠ 0 := by intro hh; rw [defect_eq,hh,h] at hd; linarith
    refine ⟨(x.2,x.1),?_,?_⟩
    · change 2*k*(dot x.1 x.2+dot x.2 x.1) ≠ 0
      apply mul_ne_zero (mul_ne_zero two_ne_zero hk)
      rw [show dot x.2 x.1 = dot x.1 x.2 by simp [dot,mul_comm]]
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero he
    · change cross x.2 x.2+cross x.1 x.1 = 0
      simp [cross,mul_comm]
  · refine ⟨(x.1,-x.2),?_,?_⟩
    · change 2*k*(dot x.1 x.1+dot x.2 (-x.2)) ≠ 0
      apply mul_ne_zero (mul_ne_zero two_ne_zero hk)
      rw [show dot x.2 (-x.2) = -dot x.2 x.2 by simp [dot]; ring,← sub_eq_add_neg]
      exact sub_ne_zero.mpr h
    · change cross x.1 x.2+cross x.1 (-x.2) = 0
      simp [cross,Prod.ext_iff]

theorem extra_dimension {x : State} (hd : 0 < defect x) {k : ℝ} (hk : k ≠ 0) :
    finrank ℝ (D x k).range = finrank ℝ (G x).range + 1 := by
  obtain ⟨v,hv,hn⟩ := scalar_direction hd hk
  have he : (LinearMap.snd ℝ ℝ Point).ker ≤ (D x k).range := by
    intro w hw
    change w.2 = 0 at hw
    refine ⟨(w.1/(D x k v).1) • v,?_⟩
    rw [map_smul]
    apply Prod.ext
    · exact div_mul_cancel₀ _ hv
    · change (w.1/(D x k v).1) • (D x k v).2 = _
      rw [hn,smul_zero,hw]
  have hi : Function.Injective (LinearMap.inl ℝ ℝ Point) :=
    fun _ _ h => congrArg Prod.fst h
  rw [rank_split,inf_eq_right.mpr he,LinearMap.ker_snd,
    LinearMap.finrank_range_of_inj hi,Module.finrank_self]

theorem generic_rank {x : State} (hc : χ x ≠ 0) (hd : 0 < defect x) {k : ℝ} (hk : k ≠ 0) :
    finrank ℝ (D x k).range = 4 ∧ finrank ℝ (D x k).ker = 2 := by
  have hr := extra_dimension hd hk
  rw [independent hc] at hr
  have hh := (D x k).finrank_range_add_finrank_ker
  rw [hr] at hh
  simp [State,Point,finrank_prod] at hh
  exact ⟨hr,Nat.add_left_cancel hh⟩

theorem collinear_rank {x : State} (hc : χ x = 0) (hx : x ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    finrank ℝ (D x k).range = 3 := by
  have hp : 0 < I x := by
    by_cases hy : x.2 = 0
    · have hn : x.1 ≠ 0 := by intro h; exact hx (Prod.ext h hy)
      simpa [I,hy,dot] using dot_pos hn
    by_cases hz : x.1 = 0
    · simpa [I,hz,dot] using dot_pos hy
    exact add_pos (dot_pos hz) (dot_pos hy)
  have hd : 0 < defect x := by
    simp [defect,chiSq,hc,dot]
    positivity
  rw [extra_dimension hd hk,collinear hc hx]

theorem blind_rank (x : State) : finrank ℝ (D x 0).range = finrank ℝ (G x).range := by
  have he : (D x 0).range ⊓ (LinearMap.snd ℝ ℝ Point).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    exact Prod.ext (by simp [D]) hv
  rw [rank_split,he,finrank_bot,add_zero]

theorem maximal_rank {x : State} (hd : defect x = 0) (hp : 0 < I x) (k : ℝ) :
    finrank ℝ (D x k).range = 3 := by
  have hc : χ x ≠ 0 := by
    intro h
    simp [defect,chiSq,h,dot] at hd
    linarith
  rw [defect_eq] at hd
  have hn : dot x.1 x.1 = dot x.2 x.2 := by nlinarith [sq_nonneg (dot x.1 x.2)]
  have ht : dot x.1 x.2 = 0 := by nlinarith [sq_nonneg (dot x.1 x.1-dot x.2 x.2)]
  have he : (D x k).range ⊓ (LinearMap.snd ℝ ℝ Point).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    have hh : dot (χ x) (G x v) = dot x.2 x.2 * dot x.1 v.1 + dot x.1 x.1 * dot x.2 v.2 -
        dot x.1 x.2 * (dot x.1 v.2+dot x.2 v.1) := by
      simp [G,χ,dot,cross]
      ring
    have hh' : G x v = 0 := hv
    rw [hh',ht,hn,zero_mul,sub_zero,← mul_add,show dot (χ x) 0 = 0 by simp [dot]] at hh
    unfold I at hp
    have hh'' := (mul_eq_zero.mp hh.symm).resolve_left (show dot x.2 x.2 ≠ 0 by linarith)
    exact Prod.ext (by simp [D,hh'']) hv
  rw [rank_split,he,finrank_bot,independent hc]

theorem origin (k : ℝ) : D 0 k = 0 := by
  apply LinearMap.ext
  intro v
  simp [D,G,dot,cross]

def observed (f : ℝ → ℝ) (x : State) : Record := (f (I x),χ x)
def scalar (b t : ℝ) := b*Real.sqrt t/(1+Real.sqrt t)
def sensitivity (b t : ℝ) := b/(2*Real.sqrt t*(1+Real.sqrt t)^2)

private theorem quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) : HasDerivAt (fun t : ℝ => a+t • b + (t*t) • c) b 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have he := ((h.smul_const b).const_add a).add ((h.mul h).smul_const c)
  simpa only [Pi.add_def,Pi.mul_def,one_mul,zero_mul,mul_zero,add_zero,zero_smul,one_smul] using he

theorem differential {f : ℝ → ℝ} {x : State} {k : ℝ} (hf : HasDerivAt f k (I x)) :
    (fderiv ℝ (observed f) x).toLinearMap = D x k := by
  have hi : DifferentiableAt ℝ I x := by unfold I dot; fun_prop
  have hc : DifferentiableAt ℝ χ x := by unfold χ cross; fun_prop
  have hd : DifferentiableAt ℝ (observed f) x :=
    (hf.differentiableAt.comp x hi).prodMk hc
  apply LinearMap.ext
  intro v
  let l := fun t : ℝ => x+t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hz : x = l 0 := by simp [l]
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hz
  have h1 : HasDerivAt (I ∘ l) (2*(dot x.1 v.1+dot x.2 v.2)) 0 := by
    convert quadratic (I x) (2*(dot x.1 v.1+dot x.2 v.2)) (I v) using 1
    funext t
    simp [l,I,dot]
    ring
  have h2 : HasDerivAt (χ ∘ l) (G x v) 0 := by
    convert quadratic (χ x) (G x v) (χ v) using 1
    funext t
    simp [l,χ,G,cross,Prod.ext_iff]
    exact ⟨by ring,by ring,by ring⟩
  have h3 := hf.comp_of_eq 0 h1 (congrArg I hz)
  have h4 := h3.prodMk h2
  change HasDerivAt (observed f ∘ l) _ 0 at h4
  rw [show k * (2*(dot x.1 v.1+dot x.2 v.2)) = 2*k*(dot x.1 v.1+dot x.2 v.2) by ring] at h4
  exact he.unique h4

theorem derivative_scalar (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (scalar b) (sensitivity b t) t := by
  have hh := Real.hasDerivAt_sqrt ht.ne'
  convert (hh.const_mul b).div (hh.const_add 1) (by positivity) using 1
  · rfl
  unfold sensitivity
  field_simp
  ring

theorem I_pos {x : State} (hx : x ≠ 0) : 0 < I x := by
  by_cases hy : x.2 = 0
  · have hn : x.1 ≠ 0 := by intro h; exact hx (Prod.ext h hy)
    simpa [I,hy,dot] using dot_pos hn
  by_cases hz : x.1 = 0
  · simpa [I,hz,dot] using dot_pos hy
  exact add_pos (dot_pos hz) (dot_pos hy)

theorem staged_rank {x : State} (hc : χ x ≠ 0) (hd : 2*Real.sqrt (chiSq x) < I x)
    {b : ℝ} (hb : b ≠ 0) :
    let f := (fderiv ℝ (observed (scalar b)) x).toLinearMap
    finrank ℝ f.range = 4 ∧ finrank ℝ f.ker = 2 := by
  have hi : 0 < I x := by linarith [Real.sqrt_nonneg (chiSq x)]
  have hs : 0 < defect x := by
    unfold defect
    nlinarith [Real.sq_sqrt (show 0 ≤ chiSq x from (dot_pos hc).le),Real.sqrt_nonneg (chiSq x)]
  dsimp only
  rw [differential (derivative_scalar b hi)]
  exact generic_rank hc hs (div_ne_zero hb (by positivity))

theorem scalar_recovery {b t : ℝ} (hb : b ≠ 0) :
    scalar b t/(b-scalar b t) = Real.sqrt t := by
  have hn : 1 + Real.sqrt t ≠ 0 := by positivity
  have he : b-scalar b t = b/(1+Real.sqrt t) := by unfold scalar; field_simp; ring
  rw [he,scalar]
  field_simp

theorem invisible (x : State) (k : ℝ) :
    D x k (-x.2,x.1) = 0 ∧ D x k (cross (χ x) x.1,cross (χ x) x.2) = 0 := by
  constructor <;> apply Prod.ext <;> simp [D,G,χ,cross,dot,Prod.ext_iff] <;>
    first | (right; ring1) | exact ⟨by ring,by ring,by ring⟩

theorem origin_nondiff {b : ℝ} (hb : b ≠ 0) :
    ¬ DifferentiableAt ℝ (observed (scalar b)) 0 := by
  intro hd
  let l := fun t : ℝ => (((t,0,0),0) : State)
  have hl : DifferentiableAt ℝ l 0 := by unfold l; fun_prop
  have hx : DifferentiableAt ℝ (observed (scalar b)) (l 0) := hd
  have hg := (hx.comp (0:ℝ) hl).fst
  let g := fun t => (observed (scalar b) (l t)).1
  have hg' : DifferentiableAt ℝ g 0 := hg
  have hn : b-g 0 ≠ 0 := by simpa [g,observed,scalar,l,I,dot] using hb
  have ha : g / (fun t => b-g t) = (abs : ℝ → ℝ) := by
    funext t
    change scalar b (I (l t)) / (b-scalar b (I (l t))) = _
    rw [scalar_recovery hb,show I (l t) = t^2 by simp [l,I,dot,sq],Real.sqrt_sq_eq_abs]
  apply not_differentiableAt_abs_zero
  rw [← ha]
  exact hg'.div (differentiableAt_const _ |>.sub hg') hn

theorem kernel_directions {x : State} (hc : χ x ≠ 0) (hd : 0 < defect x)
    (s t : ℝ) (he : s • (-x.2,x.1) + t • (cross (χ x) x.1,cross (χ x) x.2) = 0) :
    s = 0 ∧ t = 0 := by
  let U : State := (-x.2,x.1)
  let V : State := (cross (χ x) x.1,cross (χ x) x.2)
  let B := fun u v : State => dot u.1 v.1+dot u.2 v.2
  have h1 : B U U = I x := by simp [B,U,I,dot]; ring
  have h2 : B U V = -2*chiSq x := by simp [B,U,V,dot,χ,cross,chiSq]; ring
  have h3 : B V U = -2*chiSq x := by simp [B,U,V,dot,χ,cross,chiSq]; ring
  have h4 : B V V = chiSq x * I x := by simp [B,V,dot,χ,cross,chiSq,I]; ring
  have h (w : State) : s*B w U+t*B w V = 0 := by
    have hlin : s*B w U+t*B w V = B w (s • U + t • V) := by simp [B,dot]; ring
    change s • U+t • V = 0 at he
    rw [hlin,he]
    simp [B,dot]
  have hu := h U
  have hv := h V
  rw [h1,h2] at hu
  rw [h3,h4] at hv
  have hn : 0 < chiSq x*defect x := mul_pos (dot_pos hc) hd
  constructor
  · apply (mul_eq_zero.mp (show s*(chiSq x*defect x) = 0 from ?_)).resolve_right hn.ne'
    unfold defect
    linear_combination chiSq x*I x*hu+2*chiSq x*hv
  · apply (mul_eq_zero.mp (show t*(chiSq x*defect x) = 0 from ?_)).resolve_right hn.ne'
    unfold defect
    linear_combination 2*chiSq x*hu+I x*hv

theorem exceptional {x : State} (hx : x ≠ 0) {b : ℝ} (hb : b ≠ 0)
    (hs : χ x = 0 ∨ I x = 2*Real.sqrt (chiSq x)) :
    finrank ℝ (fderiv ℝ (observed (scalar b)) x).toLinearMap.range = 3 := by
  have hp := I_pos hx
  rw [differential (derivative_scalar b hp)]
  rcases hs with hc|hm
  · exact collinear_rank hc hx (div_ne_zero hb (by positivity))
  · apply maximal_rank _ hp
    have hh : 0 ≤ chiSq x := by
      by_cases hc : χ x = 0
      · simp [chiSq,hc,dot]
      · exact (dot_pos hc).le
    rw [defect,hm,mul_pow,Real.sq_sqrt hh]
    ring

open Classical in
theorem blind_all (x : State) :
    finrank ℝ (fderiv ℝ (observed (scalar 0)) x).toLinearMap.range =
      if x = 0 then 0 else if χ x = 0 then 2 else 3 := by
  have hh : HasDerivAt (scalar 0) 0 (I x) := by
    rw [show scalar 0 = fun _ => 0 by funext t; simp [scalar]]
    exact hasDerivAt_const _ _
  rw [differential hh]
  by_cases hx : x = 0
  · subst x
    simp [origin]
  rw [blind_rank]
  by_cases hc : χ x = 0
  · simpa [hx,hc] using collinear hc hx
  · simpa [hx,hc] using independent hc

end TriOctagon.StagedRank
