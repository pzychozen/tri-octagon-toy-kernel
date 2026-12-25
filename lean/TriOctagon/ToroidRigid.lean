module

public import TriOctagon.Toroid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Finite exponentials and the obstruction to a rigidly rotating
azimuthal intensity in the given Gaussian family. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Toroid
open scoped ComplexConjugate

def E (a x : ℝ) := (Real.exp (a*x) : ℂ)

theorem exp_split (a x y : ℝ) : E a (x+y) = E a x*E a y := by
  simp [E,mul_add,Real.exp_add]

theorem exp_distinct {a b x : ℝ} (ha : b < a) (hx : 0 < x) : E a x - E b x ≠ 0 := by
  unfold E
  exact sub_ne_zero.mpr (Complex.ofReal_injective.ne
    (Real.exp_injective.ne (mul_lt_mul_of_pos_right ha hx).ne'))

/-- Translate and subtract once for each lower term. Repeated lower
exponents are allowed. The highest one has a nonzero multiplier. -/
theorem dominant {ι : Type} (s : Finset ι) (μ : ι → ℝ) {a : ℝ} (ha : 0 < a)
    (hm : ∀ i ∈ s, μ i < a) (d : ι → ℂ) (z K : ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ Set.Icc 0 ε, z*E a x + ∑ i ∈ s, d i*E (μ i) x = K) : z = 0 := by
  classical
  induction s using Finset.induction_on generalizing d z K ε with
  | empty =>
    have he : z*(E a ε-E 0 ε) = 0 := by
      have h1 := h 0 ⟨le_rfl,hε.le⟩
      have h2 := h ε ⟨hε.le,le_rfl⟩
      simp only [Finset.sum_empty,add_zero] at h1 h2
      rw [mul_sub,h2,show E 0 ε = E a 0 by simp [E],h1,sub_self]
    exact (mul_eq_zero.mp he).resolve_right (exp_distinct ha hε)
  | @insert i s hi ih =>
    let b := E (μ i) (ε/2)
    have hh : 0 < ε/2 := by linarith
    have hn := exp_distinct (hm i (Finset.mem_insert_self _ _)) hh
    apply (mul_eq_zero.mp (ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j => d j * (E (μ j) (ε/2)-b)) (z*(E a (ε/2)-b)) (K-b*K) hh ?_)).resolve_right hn
    intro x hx
    have h1 := h x ⟨hx.1,by linarith [hx.2]⟩
    have h2 := h (x+ε/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hs : ∑ j ∈ s, d j*(E (μ j) (ε/2)-b)*E (μ j) x =
        (∑ j ∈ s, d j*E (μ j) (x+ε/2))-b*∑ j ∈ s, d j*E (μ j) x := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [exp_split]
      ring
    rw [hs]
    rw [Finset.sum_insert hi] at h1 h2
    rw [exp_split,exp_split (μ i)] at h2
    unfold b
    linear_combination h2 - E (μ i) (ε/2)*h1

theorem flat_intensity {ι : Type} [Fintype ι] {μ : ι → ℝ} (hp : ∀ i, 0 < μ i)
    (hi : Function.Injective μ) (d : ι → ℂ) (K : ℝ)
    (h : ∀ x ∈ Set.Icc 0 (1:ℝ), ‖∑ i, d i*E (μ i) x‖^2 = K) : ∀ i, d i = 0 := by
  classical
  intro i
  by_contra hn
  let s := Finset.univ.filter (fun j => d j ≠ 0)
  obtain ⟨L,hL,hm⟩ := Finset.exists_max_image s μ ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  let prod := s ×ˢ s
  let c (p : ι × ι) := d p.1 * conj (d p.2)
  let rate (p : ι × ι) := μ p.1+μ p.2
  have htop (p : ι × ι) (hmem : p ∈ prod.erase (L,L)) : rate p < rate (L,L) := by
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hmem
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hs
    apply lt_of_le_of_ne (add_le_add (hm _ ha) (hm _ hb))
    intro he
    exact hne (Prod.ext (hi (by linarith [hm _ ha,hm _ hb])) (hi (by linarith [hm _ ha,hm _ hb])))
  have he : c (L,L) = 0 := by
    refine dominant _ rate (add_pos (hp _) (hp _)) htop c _ K zero_lt_one ?_
    intro x hx
    have hm' : (L,L) ∈ prod := Finset.mem_product.mpr ⟨hL,hL⟩
    rw [Finset.add_sum_erase prod (fun p => c p*E (rate p) x) hm']
    have hs : (∑ i ∈ s, d i * E (μ i) x) = ∑ i, d i * E (μ i) x := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hz : d j = 0 := by simpa [s] using hj
      rw [hz,zero_mul]
    rw [← h x hx,← hs,Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
    unfold prod
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [c,rate,E,map_mul,add_mul,Real.exp_add,Complex.ofReal_mul,Complex.conj_ofReal]
    ring
  have hc := (Finset.mem_filter.mp hL).2
  exact (mul_ne_zero hc (by simpa using hc : conj (d L) ≠ 0)) he

/-- Composing reflections gives an interval of periods. No continuity of
the intensity profile itself is needed. -/
theorem rigid_constant {I : Set ℝ} (hI : I.OrdConnected) {γ : ℝ → ℝ}
    (hg : ContinuousOn γ I) (hn : ∃ u ∈ I, ∃ v ∈ I, γ u < γ v)
    {H : ℝ → ℝ} (he : ∀ t ∈ I, ∀ φ, H (φ-γ t) = H (-φ-γ t)) (x y : ℝ) : H x = H y := by
  obtain ⟨u,hu,v,hv,hlt⟩ := hn
  have hd : 0 < γ v - γ u := by linarith
  have hh := hI.isPreconnected.intermediate_value hu hv hg
  obtain ⟨n,hn'⟩ := exists_nat_gt (|y-x| / (γ v-γ u))
  have hpos : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hd.le) hn'
  rw [div_lt_iff₀ hd] at hn'
  let d := (y-x)/n
  have hsmall : |d| < γ v-γ u := by
    unfold d
    rw [abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,mul_comm]
    exact hn'
  obtain ⟨s,hs,hs'⟩ := hh (show (γ v+γ u)/2+d/4 ∈ Set.Icc (γ u) (γ v) by
    constructor <;> linarith [(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2])
  obtain ⟨t,ht,ht'⟩ := hh (show (γ v+γ u)/2-d/4 ∈ Set.Icc (γ u) (γ v) by
    constructor <;> linarith [(abs_lt.mp hsmall).1,(abs_lt.mp hsmall).2])
  have hp (z : ℝ) : H z = H (z+d) := by
    have h1 := he s hs (z+γ s)
    have h2 := he t ht (-(z+γ s)-γ s + γ t)
    rw [add_sub_cancel_right] at h1 h2
    rw [h1,h2]
    congr 1
    linarith
  have hnat (m : ℕ) : H x = H (x+m*d) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.trans (hp _)
  simpa [d,mul_div_cancel₀ _ hpos.ne'] using hnat n

def D (s a C r θ φ : ℝ) (n : ℕ) : ℝ :=
  (s^n*(a*r))^2+(s^n*r)^2+C^2+2*(s^n*(a*r))*(s^n*r)*Real.cos θ -
    2*C*(s^n*(a*r)+s^n*r*Real.cos θ)*Real.cos φ

def amplitude {N : ℕ} (s a C r α : ℝ) (A : Fin N → ℂ) (b : Fin N → ℝ)
    (P θ φ : ℝ) : ℂ :=
  ∑ n, A n * (Real.exp (-α*D s a C r θ φ n.val) : ℂ) * Real.cos (P+b n)

theorem rigid_zero {N : ℕ} {s a C r α : ℝ} (hs : 1 < s) (ha : 1 < a)
    (hC : 0 < C) (hr : 0 < r) (hα : 0 < α) (A : Fin N → ℂ) (b : Fin N → ℝ)
    (P : ℝ → ℝ) {I : Set ℝ} (hI : I.OrdConnected) {γ : ℝ → ℝ}
    (hg : ContinuousOn γ I) (hn : ∃ u ∈ I, ∃ v ∈ I, γ u < γ v)
    (H : ℝ → ℝ → ℝ)
    (h : ∀ t ∈ I, ∀ θ φ, ‖amplitude s a C r α A b (P t) θ φ‖^2 = H θ (φ-γ t)) :
    ∀ t ∈ I, (∀ n, A n * (Real.cos (P t+b n) : ℂ) = 0) ∧
      ∀ θ φ, amplitude s a C r α A b (P t) θ φ = 0 := by
  have hz (u : ℝ) (hu : u ∈ I) (φ : ℝ) : H 0 (φ-γ u) = H 0 (-φ-γ u) := by
    rw [← h _ hu,← h _ hu]
    simp only [amplitude,D,Real.cos_neg]
  intro t ht
  let μ (n : Fin N) := (2*α*C*(a*r+r))*s^n.val
  let B (n : Fin N) := -α*((s^n.val*(a*r+r))^2+C^2)
  let d (n : Fin N) := A n * (Real.cos (P t + b n) : ℂ) * (Real.exp (B n) : ℂ)
  have hs0 : 0 < s := by linarith
  have ha0 : 0 < a := by linarith
  have hp (n : Fin N) : 0 < μ n := by unfold μ; positivity
  have hi : StrictMono μ := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (pow_right_strictMono₀ hs hij) (by positivity)
  have hf (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖∑ n, d n*E (μ n) x‖^2 = H 0 0 := by
    let φ := Real.arccos x
    have hc : Real.cos φ = x := Real.cos_arccos (by linarith [hx.1]) hx.2
    have he : ∑ n, d n*E (μ n) x = amplitude s a C r α A b (P t) 0 φ := by
      apply Finset.sum_congr rfl
      intro n _
      have he' : -α*D s a C r 0 φ n.val = B n + μ n*x := by
        unfold D B μ
        rw [hc,Real.cos_zero]
        ring
      rw [he',Real.exp_add,Complex.ofReal_mul]
      unfold E d
      ring
    rw [he,h _ ht]
    exact rigid_constant hI hg hn hz _ _
  have hn' (n : Fin N) : A n * (Real.cos (P t+b n) : ℂ) = 0 := by
    have hd := flat_intensity hp hi.injective d _ hf n
    exact (mul_eq_zero.mp hd).resolve_right (by exact_mod_cast (Real.exp_pos (B n)).ne')
  refine ⟨hn',fun θ φ => ?_⟩
  apply Finset.sum_eq_zero
  intro n _
  rw [mul_right_comm,hn',zero_mul]

end TriOctagon.Toroid
