module

public import TriOctagon.StripGraph

/-! The derivative intervals enclose the actual harmonic-three step in the host slice. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripGraph
open Boxes ZInterval StripJet Alternating Filter Topology
open scoped ComplexConjugate

structure Input (w : Region) (p : Model) (z : V) : Prop where
  u : ∀ i, In (host i) (p.u i)
  k : ∀ i, In (well i) (p.k i)
  l : In w.L p.l
  ε : In onsite p.ε
  g : p.g = 1/5
  state : ∀ i, In (w.X i) (z i)
  valid : ∀ i, (rad w i).ok = true ∧ 0 < (rad w i).v.lo

theorem basis_bound {u : BranchChart.U} (hu : ∀ i, In (host i) (u i))
    (b : Bool) (i : Site) : In (B b i) (BranchChart.basis u b i) := by
  have ha : In a (BranchChart.a u) := radical ((hu 0).pow2.add (hu 1).pow2) (by decide +kernel)
  have hr : In r (BranchChart.r u) :=
    radical (((hu 0).pow2.add (hu 1).pow2).add (hu 2).pow2) (by decide +kernel)
  have hi := reciprocal ha (by decide +kernel)
  have hj := reciprocal (ha.mul hr) (by decide +kernel)
  unfold B BranchChart.basis
  split
  · rw [div_eq_mul_inv]
    refine In.mul ?_ hj
    split
    · exact (hu 0).mul (hu 2)
    split
    · exact (hu 1).mul (hu 2)
    · exact negative ha.pow2
  · rw [div_eq_mul_inv]
    refine In.mul ?_ hi
    split
    · exact hu 1
    split
    · exact negative (hu 0)
    · simpa using exactInt 0

def input (p : Model) (y : V) := BranchChart.slice p.u y
def stage (p : Model) (y : V) := Native.pre p.ε p.g p.k (input p y)
def turned (p : Model) (y : V) := F p (input p y)
def anc (p : Model) (y : V) := anchor p (turned p y)
def out (p : Model) (y : V) := quotient p (input p y)

variable {w : Region} {p : Model} {z : V}

theorem Input.real (h : Input w p z) (i : Site) :
    Enc z (xr w i) (fun x => (input p x i).re) := by
  have ht := (constant (h.u i)).add (variable_bound (h.state (coord i)))
  simp only [input,BranchChart.slice]
  unfold xr coord at *
  split
  · rename_i hi
    simpa only [hi,ite_true] using ht
  · rename_i hi
    split <;> rename_i hj <;>
      simpa only [hi,hj,ite_true,ite_false,show (1:Site) ≠ 0 by decide] using ht

theorem Input.imag (h : Input w p z) (i : Site) :
    Enc z (xi w i) (fun x => (input p x i).im) :=
  ((constant (basis_bound h.u false i)).mul (variable_bound (h.state 3))).add
    ((constant (basis_bound h.u true i)).mul (variable_bound (h.state 4)))

theorem Input.coeff (h : Input w p z) (i : Site) :
    Enc z (factor w i) (fun x => 3/5 + p.ε * (p.k i - Complex.normSq (input p x i))) := by
  simp only [Complex.normSq_apply]
  exact (constant (show In (tenth 6) (3/5) by norm_num [In,tenth,S])).add
    ((constant h.ε).mul ((constant (h.k i)).sub
      (((h.real i).mul (h.real i)).add ((h.imag i).mul (h.imag i)))))

theorem Input.real_pre (h : Input w p z) (i : Site) :
    Enc z (pr w i) (fun x => (stage p x i).re) := by
  refine (((h.coeff i).mul (h.real i)).add
    ((constant (show In (tenth 2) (1/5) by norm_num [In,tenth,S])).mul
      ((h.real (i-1)).add (h.real (i+1))))).congr ?_
  intro _
  filter_upwards with x
  simp [stage,Native.pre,Native.lap,h.g,← Complex.ofReal_pow,Complex.sq_norm]
  ring

theorem Input.imag_pre (h : Input w p z) (i : Site) :
    Enc z (pi w i) (fun x => (stage p x i).im) := by
  refine (((h.coeff i).mul (h.imag i)).add
    ((constant (show In (tenth 2) (1/5) by norm_num [In,tenth,S])).mul
      ((h.imag (i-1)).add (h.imag (i+1))))).congr ?_
  intro _
  filter_upwards with x
  simp [stage,Native.pre,Native.lap,h.g,← Complex.ofReal_pow,Complex.sq_norm]
  ring

theorem Input.radius (h : Input w p z) (i : Site) :
    Enc z (rad w i) (fun x => ‖stage p x i‖) := by
  simp only [Complex.norm_def,Complex.normSq_apply]
  exact (((h.real_pre i).mul (h.real_pre i)).add ((h.imag_pre i).mul (h.imag_pre i))).sqrt

theorem Input.nonzero (h : Input w p z) (i : Site) : ∀ᶠ x in 𝓝 z, stage p x i ≠ 0 := by
  obtain ⟨u,d,_⟩ := h.radius i (h.valid i).1
  exact (d.continuousAt.eventually (lt_mem_nhds (positive_of u (h.valid i).2))).mono
    fun _ hx => norm_pos_iff.mp hx

theorem Input.live (h : Input w p z) : regular p (input p z) :=
  fun i => (h.nonzero i).self_of_nhds

theorem Input.wedge_bound (h : Input w p z) (i j : Site) :
    Enc z (wedge w i j) (fun x => Real.sin ((stage p x j).arg - (stage p x i).arg)) := by
  refine ((((h.imag_pre j).mul (h.real_pre i)).sub ((h.real_pre j).mul (h.imag_pre i))).mul
    ((h.radius i).mul (h.radius j)).inv).congr ?_
  intro _
  filter_upwards [h.nonzero i,h.nonzero j] with y hi hj
  rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hi,Complex.cos_arg hj]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem Input.harmonic (h : Input w p z) (i j : Site) :
    Enc z (term w i j) (fun x => Native.pair (stage p x i) (stage p x j)) := by
  have ht := h.wedge_bound i j
  simp only [Native.pair,Real.sin_three_mul,pow_succ,pow_zero,one_mul]
  exact ((constant (show In (int 3) 3 by simpa using exactInt 3)).mul ht).sub
    ((constant (show In (int 4) 4 by simpa using exactInt 4)).mul ((ht.mul ht).mul ht))

theorem Input.kick (h : Input w p z) (i : Site) :
    Enc z (delta w i) (fun x => Native.kick p.l (stage p x) i) :=
  (constant h.l).mul ((h.harmonic i (i-1)).add (h.harmonic i (i+1)))

theorem Input.turn_re (h : Input w p z) (i : Site) :
    Enc z (fr w i) (fun x => (turned p x i).re) := by
  change Enc z (fr w i) (fun x => (Native.turn (stage p x i) (Native.kick p.l (stage p x) i)).re)
  simp only [Native.turn,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact ((h.real_pre i).mul (h.kick i).cos).sub ((h.imag_pre i).mul (h.kick i).sin)

theorem Input.turn_im (h : Input w p z) (i : Site) :
    Enc z (fi w i) (fun x => (turned p x i).im) := by
  change Enc z (fi w i) (fun x => (Native.turn (stage p x i) (Native.kick p.l (stage p x) i)).im)
  simp only [Native.turn,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact ((h.real_pre i).mul (h.kick i).sin).add ((h.imag_pre i).mul (h.kick i).cos)

theorem dot_bound {x : Site → Jet} {f : V → Site → ℝ} {b : Site → Box} {u : BranchChart.U}
    (hb : ∀ i, In (b i) (u i)) (hf : ∀ i, Enc z (x i) (fun y => f y i)) :
    Enc z (inner b x) (fun y => BranchChart.dot u (f y)) :=
  (((constant (hb 0)).mul (hf 0)).add ((constant (hb 1)).mul (hf 1))).add
    ((constant (hb 2)).mul (hf 2))

theorem Input.anc_re (h : Input w p z) : Enc z (hr w) (fun x => (anc p x).re) := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  simp only [anc,anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
    Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton]
  simp [← add_assoc]
  exact dot_bound (f := fun y i => (turned p y i).re) h.u h.turn_re

theorem Input.anc_im (h : Input w p z) : Enc z (hi w) (fun x => (anc p x).im) := by
  simp only [anc,BranchChart.on_plane]
  exact dot_bound (f := fun y i => (turned p y i).im) h.u h.turn_im

theorem Input.denom (h : Input w p z) :
    Enc z (scale w) (fun x => ‖anc p x‖⁻¹) := by
  simp only [Complex.norm_def,Complex.normSq_apply]
  exact ((h.anc_re.mul h.anc_re).add (h.anc_im.mul h.anc_im)).sqrt.inv

theorem Input.out_re (h : Input w p z) (i : Site) :
    Enc z (qr w i) (fun x => (out p x i).re) := by
  refine ((((h.turn_re i).mul h.anc_re).add ((h.turn_im i).mul h.anc_im)).mul h.denom).congr ?_
  intro _
  filter_upwards with x
  change (conj (anc p x / (‖anc p x‖ : ℂ)) * turned p x i).re = _
  simp [div_eq_mul_inv,← Complex.ofReal_inv]
  ring

theorem Input.out_im (h : Input w p z) (i : Site) :
    Enc z (qi w i) (fun x => (out p x i).im) := by
  refine ((((h.turn_im i).mul h.anc_re).sub ((h.turn_re i).mul h.anc_im)).mul h.denom).congr ?_
  intro _
  filter_upwards with x
  change (conj (anc p x / (‖anc p x‖ : ℂ)) * turned p x i).im = _
  simp [div_eq_mul_inv,← Complex.ofReal_inv]
  ring

theorem Input.row (h : Input w p z) (i : Fin 5) :
    Enc z (jac w i) (fun y => BranchChart.q p y i) := by
  fin_cases i
  · exact (h.out_re 0).sub (constant (h.u 0))
  · exact (h.out_re 1).sub (constant (h.u 1))
  · exact (h.out_re 2).sub (constant (h.u 2))
  · exact dot_bound (f := fun y i => (out p y i).im) (basis_bound h.u false) h.out_im
  · exact dot_bound (f := fun y i => (out p y i).im) (basis_bound h.u true) h.out_im

theorem within_sound {b : Box} {t : Strip.Cell} {x : ℝ} (hx : In b x) (hc : within b t) :
    Strip.In t (x * Strip.T) := by
  have hT : (0:ℝ) < Strip.T := by norm_num [Strip.T]
  constructor <;> apply (mul_le_mul_iff_left₀ positive).mp <;> rw [mul_right_comm x]
  · exact le_trans (by exact_mod_cast hc.1 : (t.1:ℝ)*S ≤ b.lo*(Strip.T:ℝ))
      (mul_le_mul_of_nonneg_right hx.1 hT.le)
  · exact le_trans (mul_le_mul_of_nonneg_right hx.2 hT.le)
      (by exact_mod_cast hc.2 : (b.hi:ℝ)*Strip.T ≤ t.2*(S:ℝ))

theorem Input.derivative_box (h : Input full p z) :
    ∃ d : Strip.M, HasFDerivAt (BranchChart.q p) (Strip.derivative d) z ∧
      Strip.Held Strip.D Strip.T d := by
  have hd : DifferentiableAt ℝ (BranchChart.q p) z :=
    differentiableAt_pi.mpr fun i => (h.row i (checked i).1).2.1
  let L := fderiv ℝ (BranchChart.q p) z
  let d : Strip.M := fun i j => L (Pi.single j 1) i
  have he : Strip.derivative d = L := by
    ext x i
    have hx : ∑ j, x j • (Pi.single j 1 : V) = x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change (Matrix.mulVec d x) i = L x i
    conv => rhs; rw [← hx]
    simp [Matrix.mulVec,dotProduct,d, map_sum,Finset.sum_apply,mul_comm]
  refine ⟨d,he.symm ▸ hd.hasFDerivAt,fun i j => ?_⟩
  have hh := (h.row i (checked i).1).2.2 j
  rw [fderiv_apply hd] at hh
  exact within_sound hh ((checked i).2 j)

theorem Input.attraction (h : Input full p z) (he : BranchChart.q p z = Strip.reflect z) :
    ∀ᶠ y in 𝓝 z, Tendsto (fun n : ℕ => (BranchChart.q p ∘ BranchChart.q p)^[n] y)
      atTop (𝓝 z) := by
  obtain ⟨d,h₁,h₂⟩ := h.derivative_box
  exact BranchChart.shape_limit he h₁ h₂

end TriOctagon.StripGraph
