module

public import TriOctagon.Reconstruction

/-! PHASE §4. Overlap in the principal branch and a strict-width witness. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bearings
open Native Symmetry
open scoped Real ComplexConjugate

def inner (x y : Tri) := ∑ i, conj (x i)*y i
def overlap (f : Tri → Tri) (y : Data) := inner (rep y) (f (rep y))
def correction (f : Tri → Tri) (y : Data) := inner (rep y) (rep (next f y))

def Lifted (w : ℂ) (t : ℝ) : Prop := w = (‖w‖:ℂ)*rotor t
def Arc (x : Tri) (a b : ℝ) : Prop := ∀ i, ∃ t ∈ Set.Icc a b, Lifted (x i) t

theorem admitted_arc {x : Tri} (hx : Admitted x) : ∃ a, Arc x a (a+π/12) := by
  obtain ⟨a,h⟩ := hx
  exact ⟨a,fun i => (h i).2.2⟩

theorem lifted_product {w z : ℂ} {s t : ℝ} (hw : Lifted w s) (hz : Lifted z t) :
    conj w*z = ((‖w‖*‖z‖:ℝ):ℂ)*rotor (t-s) := by
  have he : conj (rotor s) * rotor t = rotor (t-s) := by
    rw [rotor,rotor,rotor,← Complex.exp_conj,← Complex.exp_add]
    simp [add_mul,sub_eq_add_neg,add_comm]
  rw [← he,Complex.ofReal_mul]
  calc
    _ = conj ((‖w‖:ℂ)*rotor s) * ((‖z‖:ℂ)*rotor t) :=
      congrArg₂ (fun b d : ℂ => conj b * d) hw hz
    _ = _ := by rw [map_mul,Complex.conj_ofReal]; ring

theorem relative_lift {x : Tri} (hx : Admitted x) {i : ZMod 3} {s t : ℝ}
    (h0 : Lifted (x 0) s) (hi : Lifted (x i) t) :
    Lifted (rep (keep x) i) (t-s) := by
  have h := lifted_product h0 hi
  have hn : (‖x 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (admitted_ne hx 0)
  unfold Lifted
  rw [rep_keep hx,rotate,norm_mul,Complex.norm_conj,anchor_unit hx,one_mul,anchor,
    map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,h,Complex.ofReal_mul]
  field_simp

theorem canonical_arc {y : Data} (hy : y ∈ retained) :
    Arc (rep y) (-(π/12)) (π/12) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨a,ha⟩ := admitted_arc hx
  obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := ha 0
  intro i
  obtain ⟨v,⟨hv1,hv2⟩,hv⟩ := ha i
  exact ⟨v-u, ⟨by linarith,by linarith⟩,relative_lift hx hu hv⟩

theorem inner_pos {x y : Tri} {a b : ℝ} (hx : Admitted x) (hy : Admitted y)
    (ha : Arc x a b) (hb : Arc y a b) (hw : b-a < π/2) : 0 < (inner x y).re := by
  rw [inner,Complex.re_sum]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := ha i
  obtain ⟨v,⟨hv1,hv2⟩,hv⟩ := hb i
  rw [lifted_product hu hv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,(rotor_coord _).1]
  exact mul_pos (mul_pos (norm_pos_iff.mpr (admitted_ne hx i))
    (norm_pos_iff.mpr (admitted_ne hy i)))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)

theorem inner_rotate (x y : Tri) {c : ℂ} (hc : ‖c‖ = 1) :
    inner (rotate c x) (rotate c y) = inner x y := by
  unfold inner
  apply Finset.sum_congr rfl
  intro i _
  have hu : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  rw [rotate,rotate,map_mul]
  calc
    _ = c * conj c * (conj (x i) * y i) := by ring
    _ = _ := by rw [hu,one_mul]

theorem overlap_factor {f : Tri → Tri} {y : Data} (hy : Admitted (f (rep y))) :
    overlap f y = increment f y * correction f y := by
  unfold overlap correction next increment
  rw [inner,inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (rebuild hy) i
  rw [rotate] at h
  rw [mul_left_comm (anchor _),h]

theorem branch {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    (u*v).arg = u.arg+v.arg := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  apply Complex.arg_mul
  · rintro rfl; simp at hu
  · rintro rfl; simp at hv
  · exact ⟨by linarith,by linarith⟩

/-- Input and output lifts can be chosen in the same narrow interval.
This is the inherited nesting premise, localized to one step. -/
def SharedArc (x z : Tri) : Prop :=
  ∃ a b, b-a ≤ π/12 ∧ Arc x a b ∧ Arc z a b

theorem anchor_positive {y : Data} {x : Tri} (hy : y ∈ retained) (hx : Admitted x)
    (hn : SharedArc (rep y) x) : 0 < (anchor x).re := by
  obtain ⟨a,b,hw,ha,hb⟩ := hn
  obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := ha 0
  obtain ⟨v,⟨hv1,hv2⟩,hv⟩ := hb 0
  have hp : 0 < (conj (rep y 0)*x 0).re := by
    rw [lifted_product hu hv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,(rotor_coord _).1]
    exact mul_pos (mul_pos (norm_pos_iff.mpr (admitted_ne (rep_props hy).1 _))
      (norm_pos_iff.mpr (admitted_ne hx _))) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
  have hnorm := norm_pos_iff.mpr (admitted_ne (rep_props hy).1 0)
  have he : rep y 0 = (‖rep y 0‖:ℂ) := by
    have he := (rep_props hy).2.2
    rw [anchor,div_eq_iff (by exact_mod_cast hnorm.ne'),one_mul] at he
    exact he
  rw [he,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  rw [anchor,Complex.div_ofReal_re]
  exact div_pos (pos_of_mul_pos_right hp hnorm.le) (norm_pos_iff.mpr (admitted_ne hx _))

theorem branch_resolved {f : Tri → Tri} {y : Data} (hy : y ∈ retained)
    (hx : Admitted (f (rep y))) (hn : SharedArc (rep y) (f (rep y))) :
    (overlap f y).arg = (increment f y).arg + (correction f y).arg := by
  have hnext : next f y ∈ retained := ⟨_,hx,rfl⟩
  have hb := inner_pos (rep_props hy).1 (rep_props hnext).1
    (canonical_arc hy) (canonical_arc hnext) (by linarith [Real.pi_pos])
  rw [overlap_factor hx]
  exact branch (anchor_positive hy hx hn) hb

variable {eps g l : ℝ} {k : Wells 3}

theorem overlap_retained (h : ChartHyp eps g l k) {x : Tri} (hx : Admitted x) :
    inner x (step eps g l k x) = overlap (step eps g l k) (keep x) := by
  rw [overlap,rep_keep hx]
  have hc : ‖conj (anchor x)‖ = 1 := by rw [Complex.norm_conj,anchor_unit hx]
  rw [step_rotate _ _ _ _ x hc (h.regular x hx),inner_rotate _ _ hc]

/-! The endpoint of the admitted witness family. Strict narrowing
alone suffices to show that this correction is not zero. -/

def witness : Tri := fun i => if i = 0 then 1 else rotor (π/12)

theorem rotor_norm (t : ℝ) : ‖rotor t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem witness_arc : Arc witness 0 (π/12) := by
  intro i
  by_cases hi : i = 0
  · exact ⟨0,⟨le_rfl,by positivity⟩,by simp [Lifted,witness,hi,rotor]⟩
  · exact ⟨π/12,⟨by positivity,le_rfl⟩,by simp [Lifted,witness,hi,rotor_norm]⟩

theorem witness_admitted : Admitted witness := by
  refine ⟨0,fun p => ?_⟩
  have he : ‖witness p‖ = 1 := by
    unfold witness
    split <;> simp [rotor_norm]
  obtain ⟨a,h1,h2⟩ := witness_arc p
  exact ⟨by rw [he]; norm_num,by rw [he]; norm_num,a,by simpa using h1,h2⟩

theorem witness_rep : rep (keep witness) = witness := by
  rw [rep_keep witness_admitted]
  have he : anchor witness = 1 := by simp [anchor,witness]
  funext i
  rw [rotate,he,map_one,one_mul]

theorem witness_negative {f : Tri → Tri} (hx : Admitted (f witness))
    {a b : ℝ} (hw : b-a < π/12) (h : Arc (f witness) a b) :
    (correction f (keep witness)).im < 0 := by
  obtain ⟨u,⟨hu1,hu2⟩,hu⟩ := h 0
  let y := rep (keep (f witness))
  have hrep := (rep_props (show keep (f witness) ∈ retained from ⟨_,hx,rfl⟩)).1
  have neg (i : ZMod 3) (hi : i ≠ 0) : (conj (witness i)*y i).im < 0 := by
    obtain ⟨v,⟨hv1,hv2⟩,hv⟩ := h i
    have hfi := relative_lift hx hu hv
    have hwi : Lifted (witness i) (π/12) := by simp [Lifted,witness,hi,rotor_norm]
    rw [lifted_product hwi hfi,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,(rotor_coord _).2]
    exact mul_neg_of_pos_of_neg
      (mul_pos (norm_pos_iff.mpr (admitted_ne witness_admitted _))
        (norm_pos_iff.mpr (admitted_ne hrep _)))
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos]))
  have zero : (conj (witness 0)*y 0).im = 0 := by
    have hfi := relative_lift hx hu hu
    rw [sub_self] at hfi
    have hzero := congrArg Complex.im (show y 0 = (‖y 0‖:ℂ)*rotor 0 from hfi)
    simpa [witness,rotor] using hzero
  rw [correction,next,witness_rep,inner,Complex.im_sum]
  change ∑ i : ZMod 3, (conj (witness i)*y i).im < 0
  have he : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton,zero]
  linarith [neg 1 (by decide),neg 2 (by decide)]

theorem witness_disagrees {f : Tri → Tri} (hx : Admitted (f witness))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π/12) (hw : b-a < π/12) (h : Arc (f witness) a b) :
    (overlap f (keep witness)).arg ≠ (increment f (keep witness)).arg := by
  have hwide : Arc (f witness) 0 (π/12) := by
    intro i
    obtain ⟨u,⟨h1,h2⟩,ht⟩ := h i
    exact ⟨u,⟨ha.trans h1,h2.trans hb⟩,ht⟩
  have hy : keep witness ∈ retained := ⟨_,witness_admitted,rfl⟩
  have hn : SharedArc (rep (keep witness)) (f (rep (keep witness))) := by
    rw [witness_rep]
    exact ⟨0,π/12,by linarith,witness_arc,hwide⟩
  rw [branch_resolved hy (by rwa [witness_rep]) hn]
  intro he
  have hz : (correction f (keep witness)).arg = 0 := by linarith
  exact (witness_negative hx hw h).ne (Complex.arg_eq_zero_iff.mp hz).2

def phaseWells : Wells 3 := fun i => if i = 0 then 999/1000 else if i = 1 then 1 else 1001/1000
def phaseStep := step (1/10) (1/60) (1/300) phaseWells

/-- Hypotheses imported mathematically by the article, made explicit in Lean. -/
structure PhaseInputs : Prop where
  chart : ChartHyp (1/10) (1/60) (1/300) phaseWells
  nesting : ∀ (x : Tri) (a b : ℝ), Admitted x → Arc x a b → b-a ≤ π/12 →
    ∃ u v : ℝ, a ≤ u ∧ v ≤ b ∧ v-u ≤ (1-3*Real.sqrt 2/200)*(b-a) ∧
      Arc (phaseStep x) u v

theorem phase_history (h : PhaseInputs) {x : Tri} (hx : Admitted x) (t : ℕ) :
    phaseStep^[t] x = rotate (anchor x * accumulated phaseStep (keep x) t)
      (rep ((next phaseStep)^[t] (keep x))) := history h.chart hx t

theorem phase_overlap (h : PhaseInputs) {x : Tri} (hx : Admitted x) :
    (inner x (phaseStep x)).arg =
      (increment phaseStep (keep x)).arg + (correction phaseStep (keep x)).arg := by
  have hy : keep x ∈ retained := ⟨_,hx,rfl⟩
  have hz := (rep_props hy).1
  obtain ⟨a,ha⟩ := admitted_arc hz
  obtain ⟨u,v,h1,h2,_,hn⟩ := h.nesting _ _ _ hz ha (by linarith)
  have hw : SharedArc (rep (keep x)) (phaseStep (rep (keep x))) := by
    refine ⟨a,a+π/12,by linarith,ha,fun i => ?_⟩
    obtain ⟨t,⟨ht1,ht2⟩,ht⟩ := hn i
    exact ⟨t,⟨h1.trans ht1,ht2.trans h2⟩,ht⟩
  exact (congrArg Complex.arg (overlap_retained h.chart hx)).trans
    (branch_resolved hy (h.chart.invariant _ hz) hw)

theorem phase_nonidentity (h : PhaseInputs) :
    (inner witness (phaseStep witness)).arg ≠
      (increment phaseStep (keep witness)).arg := by
  obtain ⟨a,b,ha,hb,hw,hn⟩ := h.nesting _ _ _ witness_admitted witness_arc (by linarith)
  have hs : b-a < π/12 := by
    nlinarith [mul_pos Real.pi_pos (show 0 < Real.sqrt 2 by positivity)]
  have he : inner witness (phaseStep witness) = overlap phaseStep (keep witness) :=
    overlap_retained h.chart witness_admitted
  rw [he]
  exact witness_disagrees (h.chart.invariant _ witness_admitted) ha hb hs hn

end TriOctagon.Bearings
