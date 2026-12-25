module

public import TriOctagon.D1Eliminate

/-! The weighted cubic balance uses the solved first and second jets.
Third-order channel corrections cancel by the exact zero-sum kick law. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology
open scoped ComplexConjugate

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h u v a b f l m n : ℝ}

theorem amp_pairing (x : Vec) (z : Tri) :
    ∑ i, (conj (z i) * amp x z i).im = 0 := by
  have hr := real_pairing 1 (1/6) (1+x) (embed z)
  rw [prestage] at hr
  have he (i : Site) : (conj (embed z i) * embed (stage 1 x z) i).im =
      (1/2:ℝ) * (conj (z i)*amp x z i).im := by
    simp only [embed,stage,map_mul,Complex.ofReal_one,one_mul]
    rw [mul_mul_mul_comm,Complex.conj_mul',← Complex.ofReal_pow,ref_norm,
      mul_add (conj (z i)),Complex.conj_mul',← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,Complex.add_im,Complex.ofReal_im,zero_add]
  simp only [he,← Finset.mul_sum] at hr
  linarith

def torque (y : Param → Unknown) (h : ℝ) (i : Site) (t : ℝ) :=
  Complex.normSq (W y h i t) * (E h (D y h i t)).im

theorem torque_sum (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ∀ᶠ t in 𝓝 0, torque y h 0 t + torque y h 1 t + torque y h 2 t = 0 := by
  have he : ∀ᶠ t in 𝓝 0, ∀ i, amp (ray t) (w (y (h,ray t))) i +
      W y h i t * E h (D y h i t) = 0 := eventually_all.mpr (row hf hh)
  filter_upwards [he] with t ht
  have hr := amp_pairing (ray t) (w (y (h,ray t)))
  have hu (i : Site) : (conj (w (y (h,ray t)) i)*amp (ray t) (w (y (h,ray t))) i).im =
      -torque y h i t := by
    change (conj (W y h i t)*_).im = _
    rw [eq_neg_of_add_eq_zero_left (ht i),mul_neg,← mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,
      Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      ← Complex.normSq_eq_norm_sq]
    rfl
  simp only [hu,NormalForms.sum3] at hr
  linarith

theorem torque_jet {i : Site} (hw : C (W y h i) u v a f) (hd : J (D y h i) 0 l m n) :
    J (torque y h i) 0 l (m+2*u*l)
      (n-h^2*l^3/6+2*u*m+(2*a+u^2+v^2)*l) := by
  obtain ⟨_,ht⟩ := hw.intensity
  have he := ht.mul ((exponential h).2.compose hd hd.analytic)
  exact he.change (by ring) (by ring) (by ring) (by ring)

theorem third (hf : Family δ ρ r y) (hh : h ∈ rangeH)
    (h0 : C (W y h 0) u v a f) (h1 : C (W y h 1) 0 (-2*v) b 0)
    (h2 : C (W y h 2) (-u) v a (-f))
    {g k j : ℝ} (hg : J (D y h 0) 0 l m g) (hk : J (D y h 1) 0 (-2*l) 0 k)
    (hj : J (D y h 2) 0 l (-m) j) (hs : g+k+j = -3*n) :
    n = weightedThird h u v a b l m := by
  have he := (((torque_jet h0 hg).add (torque_jet h1 hk)).add (torque_jet h2 hj)).coeff
    (J.const 0) (torque_sum hf hh)
  unfold weightedThird
  linarith only [he.2.2.2,hs]

theorem actual_jets (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    C (W y h 0) (u₁ h) (v₁ h) (u₂ h) (v₂ h) ∧
    C (W y h 1) 0 (-2*v₁ h) (middle₂ h) 0 ∧
    C (W y h 2) (-u₁ h) (v₁ h) (u₂ h) (-(v₂ h)) ∧ J (N y h) 0 0 0 (2*cD h) := by
  obtain ⟨u,v,a,b,f,h0,h1,h2⟩ := shape hf hh
  obtain ⟨n,hn⟩ := rate_curve hf hh
  obtain ⟨l,m,g,k,j,hg,hk,hj,hs⟩ := forcing hf hh hn
  have hp := equations hf hh h0 h1 h2 hn hg hk hj
  have he := (third hf hh h0 h1 h2 hg hk hj hs).trans (hp.intensity hh)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,_,_⟩ := (Rows.solved hh).unique hh hp
  exact ⟨h0,h1,h2,hn.change rfl rfl rfl he⟩

theorem actual_limit (hf : Family δ ρ r y) (hh : h ∈ rangeH) : RayInput y h := by
  simpa [RayInput,N] using (actual_jets hf hh).2.2.2.cubic_limit

end TriOctagon.D1
