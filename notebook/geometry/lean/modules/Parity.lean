import Exchange

/-! Root transport on a relative return. Coefficients use the two unscaled
cyclic Fourier characters divided by 3. Here θ is a continuous argument
of the *relative* Fourier ratio. No dynamics or interpolation is assumed. -/
noncomputable section
namespace TriOctagon.OriginParity
open Readouts VesicaOrigins
open scoped ComplexConjugate

def om : ℂ := (-1 + Real.sqrt 3 * Complex.I)/2
def a (z : Triad) := (z 0 - z 2 + om * (z 1-z 2))/3
def b (z : Triad) := (z 0 - z 1 - om * (z 1-z 2))/3
def shape (z : Triad) := a z / b z

theorem omega : om^2+om+1=0 := by
  have h : ((Real.sqrt 3:ℝ):ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold om
  linear_combination (Complex.I^2/4)*h + (3:ℂ)/4 * Complex.I_sq

theorem factor (z : Triad) : delta z = -2*a z*b z := by
  unfold delta Graph.mean Graph.total bilinear a b
  linear_combination -2/9*(z 1-z 2)^2*omega

theorem regular (z : Triad) : plus z ≠ minus z ↔ a z ≠ 0 ∧ b z ≠ 0 := by
  rw [Ne,split,factor]
  simp

theorem shape_cov (z : Triad) (q d : ℂ) (hq : q ≠ 0) :
    shape (move z q d) = shape z := by
  have l : a (move z q d) = q*a z := by unfold a move;ring
  have r : b (move z q d) = q*b z := by unfold b move;ring
  rw [shape,shape,l,r,mul_div_mul_left _ _ hq]

theorem quotient (z : Triad) (nz : b z ≠ 0) :
    delta z = -2 * shape z * (b z)^2 := by
  rw [factor, shape]
  field_simp

def arc := Set.Icc (0:ℝ) 1
def half (θ : ℝ) := Complex.exp (θ * Complex.I / 2)
theorem square_half (θ : ℝ) : half θ ^ 2 = Complex.exp (θ * Complex.I) := by
  rw [half,sq,← Complex.exp_add]
  congr 1
  ring

theorem one_turn (n : ℕ) : half (2*Real.pi*n) = (-1:ℂ)^n := by
  unfold half
  push_cast
  rw [show (2:ℂ)*Real.pi*n*Complex.I/2 = (n:ℂ)*(Real.pi * Complex.I) by ring,
      Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

theorem reverse_turn (n : ℕ) : half (-(2*Real.pi*n)) = (-1:ℂ)^n := by
  have e : half (-(2*Real.pi*n)) = (half (2*Real.pi*n))⁻¹ := by
    unfold half
    rw [Complex.ofReal_neg,neg_mul,neg_div,Complex.exp_neg]
  rw [e,one_turn,← inv_pow]; simp

theorem sign_constant {f : ℝ → ℂ} (hc : ContinuousOn f arc)
    (h : ∀ t ∈ arc, f t ^ 2 = 1) (h0 : f 0 = 1) :
    ∀ t ∈ arc, f t = 1 := by
  intro t ht
  rcases sq_eq_one_iff.mp (h t ht) with e | e
  · exact e
  have c : ContinuousOn (fun x => (f x).re) (Set.Icc 0 t) :=
    Complex.continuous_re.comp_continuousOn (hc.mono (Set.Icc_subset_Icc le_rfl ht.2))
  obtain ⟨s,hs,r⟩ := intermediate_value_Icc' ht.1 c
    (show (0:ℝ) ∈ Set.Icc (f t).re (f 0).re by rw [e,h0]; norm_num)
  rcases sq_eq_one_iff.mp (h s ⟨hs.1,hs.2.trans ht.2⟩) with a|a <;> simp [a] at r

theorem transport {z : ℝ → Triad} {p : ℝ → ℂ} {u : ℝ → ℂ}
    (zc : ContinuousOn z arc) (pc : ContinuousOn p arc)
    (op : ∀ s ∈ arc, optimal (z s) (p s))
    (reg : ∀ s ∈ arc, delta (z s) ≠ 0)
    (uc : ContinuousOn u arc) (u0 : u 0 = 1)
    (sq : ∀ s ∈ arc, delta (z s) = delta (z 0) * u s ^ 2) :
    ∀ s ∈ arc, p s - Graph.mean (z s) =
      (p 0 - Graph.mean (z 0)) * u s := by
  let d (s : ℝ) := p s - Graph.mean (z s)
  have dc : ContinuousOn d arc := by
    unfold d Graph.mean Graph.total
    fun_prop
  have root (s) (h : s ∈ arc) : d s ^ 2 = delta (z s) := by
    have a := ((classify _ _).mp (op s h)).2
    rw [← all_roots,complete,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),
      sub_eq_zero] at a
    exact a
  have ini : (0:ℝ) ∈ arc := ⟨le_rfl,zero_le_one⟩
  have nn (s) (h : s ∈ arc) : d 0 * u s ≠ 0 := by
    have nz := reg s h
    rw [sq s h,← root 0 ini,← mul_pow,Ne,sq_eq_zero_iff] at nz
    exact nz
  have c : ContinuousOn (fun s => d s / (d 0 * u s)) arc :=
    dc.div (continuousOn_const.mul uc) nn
  have r (s) (h : s ∈ arc) : (d s / (d 0 * u s))^2 = 1 := by
    rw [div_pow,root s h,sq s h,mul_pow,root 0 ini,← sq s h,div_self (reg s h)]
  have d0 := nn 0 ini
  rw [u0,mul_one] at d0
  intro s hs
  exact (div_eq_one_iff_eq (nn s hs)).mp
    (sign_constant c r (by rw [u0,mul_one,div_self d0]) s hs)


theorem parity {z : ℝ → Triad} {p : ℝ → ℂ} {r θ : ℝ → ℝ}
    {ρ : ℂ} {n : ℕ}
    (zc : ContinuousOn z arc) (pc : ContinuousOn p arc)
    (op : ∀ s ∈ arc, optimal (z s) (p s))
    (reg : ∀ s ∈ arc, plus (z s) ≠ minus (z s))
    (rc : ContinuousOn r arc) (tc : ContinuousOn θ arc)
    (r0 : r 0 = 1) (r1 : r 1 = 1) (t0 : θ 0 = 0)
    (t1 : θ 1 = 2*Real.pi*n ∨ θ 1 = -(2*Real.pi*n))
    (rel : ∀ s ∈ arc, shape (z s) =
      shape (z 0) * (r s:ℂ)^2 * Complex.exp (θ s * Complex.I))
    (returns : ∀ j, z 1 j = ρ * z 0 j) :
    p 1 - Graph.mean (z 1) = ρ * (-1:ℂ)^n * (p 0 - Graph.mean (z 0)) := by
  have h0 : (0:ℝ) ∈ arc := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ arc := ⟨zero_le_one,le_rfl⟩
  have nz (s : ℝ) (hs : s ∈ arc) := ((regular _).mp (reg s hs)).2
  have nz0 := nz 0 h0
  let u (s : ℝ) := b (z s)/b (z 0) * (r s:ℂ) * half (θ s)
  have uc : ContinuousOn u arc := by
    unfold u b half
    fun_prop
  have u0 : u 0 = 1 := by simp [u,div_self nz0,r0,t0,half]
  have sq (s) (hs : s ∈ arc) : delta (z s) = delta (z 0) * u s ^ 2 := by
    rw [quotient _ (nz s hs),quotient _ nz0,rel s hs]
    unfold u
    rw [mul_pow,square_half]
    field_simp
  have good (s) (hs : s ∈ arc) : delta (z s) ≠ 0 := fun e => reg s hs ((split _).mpr e)
  have final := transport zc pc op good uc u0 sq 1 h1
  have e : b (z 1) = ρ*b (z 0) := by simp only [b,returns]; ring
  have angle : half (θ 1) = (-1:ℂ)^n := by
    rcases t1 with h|h
    · rw [h,one_turn]
    · rw [h,reverse_turn]
  rw [final]
  unfold u
  rw [angle,e,r1]
  push_cast
  field_simp


theorem exists_lift {z : ℝ → Triad} {u : ℝ → ℂ}
    (zc : ContinuousOn z arc)
    (reg : ∀ s ∈ arc, plus (z s) ≠ minus (z s))
    (uc : ContinuousOn u arc) (u0 : u 0 = 1)
    (sq : ∀ s ∈ arc, delta (z s) = delta (z 0) * u s ^ 2) :
    ∃ p, ContinuousOn p arc ∧ p 0 = plus (z 0) ∧ ∀ s ∈ arc, optimal (z s) (p s) := by
  refine ⟨fun s => Graph.mean (z s) + offset (z 0)*u s,?_,?_,?_⟩
  · unfold Graph.mean Graph.total
    fun_prop
  · simp [u0,plus]
  · intro s hs
    have h : ¬ equisided (z s) := fun e => reg s hs ((merger _).mpr e)
    rw [(two_origins _ h).2, ← all_roots, complete, add_sub_cancel_left, mul_pow,
      spread_square, ← sq s hs, sub_self, mul_zero]

theorem branch (z : Triad) (r : ℂ) (h : r^2 = delta z) :
    (Graph.mean z + r) = plus z ∨ (Graph.mean z + r) = minus z := by
  rw [← all_roots,complete,add_sub_cancel_left,h,sub_self,mul_zero]

#print axioms exists_lift
#print axioms parity
end TriOctagon.OriginParity
