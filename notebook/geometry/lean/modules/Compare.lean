import Parity

/-! Two paths have the same endpoint transport if every chord between
corresponding Fourier modes misses zero. -/
noncomputable section
namespace TriOctagon.Compare
open Readouts VesicaOrigins OriginParity

def Clear (u v : ℂ) : Prop := ∀ r ∈ arc, u + (r:ℂ) * (v-u) ≠ 0

theorem endpoints {u v : ℂ} (h : Clear u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · simpa using h 0 ⟨le_rfl,zero_le_one⟩
  · simpa using h 1 ⟨zero_le_one,le_rfl⟩

theorem slit {u v : ℂ} (h : Clear u v) : v/u ∈ Complex.slitPlane := by
  by_contra hn
  have h0 := (endpoints h).1
  have hr : (v/u).re ≤ 0 := le_of_not_gt (fun h => hn (Or.inl h))
  have hi : (v/u).im = 0 := by_contra fun h => hn (Or.inr h)
  let s := (v/u).re
  have he : v/u = (s:ℂ) := by apply Complex.ext <;> simp [s,hi]
  have hp : 0 < 1-s := by unfold s; linarith
  have hs : (1/(1-s)) ∈ arc := ⟨by positivity,(div_le_one hp).mpr (by unfold s;linarith)⟩
  apply h _ hs
  have hv : v = (s:ℂ)*u := (div_eq_iff h0).mp he
  have hp' : (1:ℂ) - s ≠ 0 := by exact_mod_cast hp.ne'
  rw [hv]
  push_cast
  field_simp
  ring

def root (u v : ℂ) := Complex.exp (Complex.log (v/u) / 2)

theorem root_sq {u v : ℂ} (h : Clear u v) : root u v ^ 2 = v/u := by
  rw [root,sq,← Complex.exp_add,add_halves,Complex.exp_log (Complex.slitPlane_ne_zero (slit h))]

theorem root_same {u : ℂ} (h : u ≠ 0) : root u u = 1 := by simp [root,div_self h]

theorem root_cont {u v : ℝ → ℂ} (uc : ContinuousOn u arc) (vc : ContinuousOn v arc)
    (h : ∀ t ∈ arc, Clear (u t) (v t)) :
    ContinuousOn (fun t => root (u t) (v t)) arc := by
  have rat := vc.div uc (fun t ht => (endpoints (h t ht)).1)
  have lg : ContinuousOn (fun t => Complex.log (v t / u t)) arc :=
    rat.clog (fun t ht => slit (h t ht))
  exact Complex.continuous_exp.comp_continuousOn (lg.div_const 2)

def Safe (z w : ℝ → Triad) : Prop :=
  ∀ t ∈ arc, Clear (a (z t)) (a (w t)) ∧ Clear (b (z t)) (b (w t))

def scale (z w : Triad) := root (a z) (a w) * root (b z) (b w)

theorem scale_cont {z w : ℝ → Triad}
    (zc : ContinuousOn z arc) (wc : ContinuousOn w arc) (h : Safe z w) :
    ContinuousOn (fun t => scale (z t) (w t)) arc := by
  have ac : Continuous a := by unfold a; fun_prop
  have bc : Continuous b := by unfold b; fun_prop
  exact (root_cont (ac.comp_continuousOn zc) (ac.comp_continuousOn wc)
    (fun t ht => (h t ht).1)).mul
      (root_cont (bc.comp_continuousOn zc) (bc.comp_continuousOn wc)
        (fun t ht => (h t ht).2))

theorem scale_sq {z w : Triad} (ha : Clear (a z) (a w)) (hb : Clear (b z) (b w)) :
    delta z * scale z w ^ 2 = delta w := by
  have h₁ := (endpoints ha).1
  have h₂ := (endpoints hb).1
  rw [factor,scale,mul_pow,root_sq ha,root_sq hb,factor]
  field_simp

theorem scale_same {z w : Triad} (ha : Clear (a z) (a w)) (hb : Clear (b z) (b w))
    (eq : w = z) : scale z w = 1 := by
  rw [eq,scale,root_same (endpoints ha).1,root_same (endpoints hb).1,one_mul]

def blend (z w : Triad) (r : ℝ) : Triad := fun i => z i + r * (w i - z i)

theorem regular_iff {z w : ℝ → Triad} :
    (∀ t ∈ arc, ∀ r ∈ arc, plus (blend (z t) (w t) r) ≠ minus (blend (z t) (w t) r)) ↔
      Safe z w := by
  have h1 (x y : Triad) (r : ℝ) : a (blend x y r) = a x + r * (a y - a x) := by
    unfold a blend; ring
  have h2 (x y : Triad) (r : ℝ) : b (blend x y r) = b x + r * (b y - b x) := by
    unfold b blend; ring
  simp only [regular,h1,h2,Safe,Clear,forall_and]

theorem optimal_square {z : Triad} {p : ℂ} (h : optimal z p) :
    (p - Graph.mean z)^2 = delta z := by
  have a := ((classify _ _).mp h).2
  rw [← all_roots,complete,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),
    sub_eq_zero] at a
  exact a

theorem tracking {z w : ℝ → Triad} {p q : ℝ → ℂ}
    (zc : ContinuousOn z arc) (wc : ContinuousOn w arc)
    (pc : ContinuousOn p arc) (qc : ContinuousOn q arc)
    (op : ∀ t ∈ arc, optimal (z t) (p t)) (oq : ∀ t ∈ arc, optimal (w t) (q t))
    (h : Safe z w) (ini : w 0 = z 0) (same : q 0 = p 0) :
    ∀ t ∈ arc, q t - Graph.mean (w t) = (p t - Graph.mean (z t)) * scale (z t) (w t) := by
  let d (t : ℝ) := (p t - Graph.mean (z t)) * scale (z t) (w t)
  let e (t : ℝ) := q t - Graph.mean (w t)
  have dc : ContinuousOn d arc := by
    apply ContinuousOn.mul _ (scale_cont zc wc h)
    unfold Graph.mean Graph.total
    fun_prop
  have ec : ContinuousOn e arc := by
    unfold e Graph.mean Graph.total
    fun_prop
  have ds (t : ℝ) (ht : t ∈ arc) : d t ^ 2 = delta (w t) := by
    unfold d
    rw [mul_pow,optimal_square (op t ht),scale_sq (h t ht).1 (h t ht).2]
  have dn (t : ℝ) (ht : t ∈ arc) : d t ≠ 0 := by
    have a₁ := (endpoints (h t ht).1).2
    have b₁ := (endpoints (h t ht).2).2
    have ne : d t ^ 2 ≠ 0 := by rw [ds t ht,factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) a₁) b₁
    exact fun eq => ne (by simp [eq])
  have rc := ec.div dc dn
  have rs (t : ℝ) (ht : t ∈ arc) : (e t / d t)^2 = 1 := by
    unfold e
    rw [div_pow,optimal_square (oq t ht),← ds t ht,div_self (pow_ne_zero 2 (dn t ht))]
  have h0 : (0:ℝ) ∈ arc := ⟨le_rfl,zero_le_one⟩
  have r0 : e 0 / d 0 = 1 := by
    apply (div_eq_one_iff_eq (dn 0 h0)).mpr
    unfold e d
    rw [scale_same (h 0 h0).1 (h 0 h0).2 ini,ini,same,mul_one]
  intro t ht
  exact (div_eq_one_iff_eq (dn t ht)).mp (sign_constant rc rs r0 t ht)

theorem endpoint {z w : ℝ → Triad} {p q : ℝ → ℂ}
    (zc : ContinuousOn z arc) (wc : ContinuousOn w arc)
    (pc : ContinuousOn p arc) (qc : ContinuousOn q arc)
    (op : ∀ t ∈ arc, optimal (z t) (p t)) (oq : ∀ t ∈ arc, optimal (w t) (q t))
    (h : Safe z w) (ini : w 0 = z 0) (fin : w 1 = z 1) (same : q 0 = p 0) : q 1 = p 1 := by
  have h1 : (1:ℝ) ∈ arc := ⟨zero_le_one,le_rfl⟩
  have e := tracking zc wc pc qc op oq h ini same 1 h1
  rw [scale_same (h 1 h1).1 (h 1 h1).2 fin,fin,mul_one] at e
  exact sub_left_inj.mp e

theorem transfer {z w : ℝ → Triad} {p : ℝ → ℂ}
    (zc : ContinuousOn z arc) (wc : ContinuousOn w arc)
    (pc : ContinuousOn p arc) (op : ∀ t ∈ arc, optimal (z t) (p t))
    (h : Safe z w) (ini : w 0 = z 0) (fin : w 1 = z 1) :
    ∃ q, ContinuousOn q arc ∧ (∀ t ∈ arc, optimal (w t) (q t)) ∧ q 0 = p 0 ∧ q 1 = p 1 := by
  let q (t : ℝ) := Graph.mean (w t) + (p t - Graph.mean (z t)) * scale (z t) (w t)
  have qc : ContinuousOn q arc := by
    have sc := scale_cont zc wc h
    unfold q Graph.mean Graph.total
    fun_prop
  have oq (t : ℝ) (ht : t ∈ arc) : optimal (w t) (q t) := by
    have ne : plus (w t) ≠ minus (w t) :=
      (regular _).mpr ⟨(endpoints (h t ht).1).2,(endpoints (h t ht).2).2⟩
    have hn : ¬ equisided (w t) := fun e => ne ((merger _).mpr e)
    rw [(two_origins _ hn).2]
    apply branch
    rw [mul_pow,optimal_square (op t ht),scale_sq (h t ht).1 (h t ht).2]
  have h0 : (0:ℝ) ∈ arc := ⟨le_rfl,zero_le_one⟩
  have hq : q 0 = p 0 := by
    unfold q
    rw [scale_same (h 0 h0).1 (h 0 h0).2 ini,ini,mul_one,add_sub_cancel]
  exact ⟨q,qc,oq,hq,endpoint zc wc pc qc op oq h ini fin hq⟩

theorem different_forces_merger {z w : ℝ → Triad} {p q : ℝ → ℂ}
    (zc : ContinuousOn z arc) (wc : ContinuousOn w arc)
    (pc : ContinuousOn p arc) (qc : ContinuousOn q arc)
    (op : ∀ t ∈ arc, optimal (z t) (p t)) (oq : ∀ t ∈ arc, optimal (w t) (q t))
    (ini : w 0 = z 0) (fin : w 1 = z 1) (same : q 0 = p 0) (different : q 1 ≠ p 1) :
    ∃ t ∈ arc, ∃ r ∈ arc, plus (blend (z t) (w t) r) = minus (blend (z t) (w t) r) := by
  by_contra! hn
  exact different (endpoint zc wc pc qc op oq (regular_iff.mp hn) ini fin same)

end TriOctagon.Compare
