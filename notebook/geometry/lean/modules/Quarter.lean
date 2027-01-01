import Parity

/-! Exchange forces a right angle, even without a chosen angular lift.
The two diameters of the resulting square are observations at two times.
No three-dimensional hinge or angular velocity is assumed. -/
noncomputable section
namespace TriOctagon.OriginQuarter
open Readouts VesicaOrigins OriginParity

def bearing (x : Triad) (p : ℂ) := (p - Graph.mean x) / b x
def unit (x : ℂ) := x / (‖x‖ : ℂ)

theorem bearing_sq {x : Triad} {p : ℂ} (op : optimal x p) (reg : plus x ≠ minus x) :
    bearing x p ^ 2 = -2 * shape x := by
  have h := (all_roots x p).mpr ((classify x p).mp op).2
  rw [complete,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),sub_eq_zero] at h
  have nz := ((regular x).mp reg).2
  rw [bearing,div_pow,h,quotient x nz,mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]

theorem bearing_ne {x : Triad} {p : ℂ} (op : optimal x p) (reg : plus x ≠ minus x) :
    bearing x p ≠ 0 := by
  obtain ⟨ha,hb⟩ := (regular x).mp reg
  intro e
  have h := bearing_sq op reg
  simp [e,OriginParity.shape,ha,hb] at h

theorem relative_sq {x y : Triad} {p q : ℂ} (op : optimal x p) (rx : plus x ≠ minus x)
    (oq : optimal y q) (ry : plus y ≠ minus y) :
    (bearing y q / bearing x p)^2 = shape y / shape x := by
  rw [div_pow,bearing_sq op rx,bearing_sq oq ry]
  exact mul_div_mul_left _ _ (by norm_num : (-2:ℂ) ≠ 0)

theorem quarter {d : ℝ → ℂ} (dc : ContinuousOn d arc) (nz : ∀ t ∈ arc, d t ≠ 0)
    (last : d 1 = -d 0) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ s : ℝ, s ≠ 0 ∧ d t / d 0 = s * Complex.I := by
  have n := nz 0 ⟨le_rfl,zero_le_one⟩
  have c := Complex.continuous_re.comp_continuousOn (dc.div_const (d 0))
  obtain ⟨t,h,e⟩ := intermediate_value_Icc' zero_le_one c
    (show (0:ℝ) ∈ Set.Icc (d 1 / d 0).re (d 0 / d 0).re by
      rw [last,neg_div,div_self n]; norm_num)
  change (d t / d 0).re = 0 at e
  have inside : t ∈ Set.Ioo (0:ℝ) 1 := by
    refine ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩
    · intro a; rw [← a,div_self n] at e; norm_num at e
    · intro a; rw [a,last,neg_div,div_self n] at e; norm_num at e
  have he : d t / d 0 = ((d t / d 0).im:ℂ)*Complex.I := by apply Complex.ext <;> simp [e]
  refine ⟨t,inside,_,?_,he⟩
  intro a
  rw [a,Complex.ofReal_zero,zero_mul] at he
  exact div_ne_zero (nz t h) n he

theorem compass {x : ℂ} {s : ℝ} (hs : s ≠ 0) (e : x = s * Complex.I) :
    unit x = Complex.I ∨ unit x = -Complex.I := by
  rw [unit,e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hs with h|h
  · right
    rw [abs_of_neg h,Complex.ofReal_neg]
    have nz : (s:ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp
  · left
    rw [abs_of_pos h]
    have nz : (s:ℂ) ≠ 0 := by exact_mod_cast hs
    field_simp

theorem square {v : ℂ} (h : v = Complex.I ∨ v = -Complex.I) :
    [1,v,-1,-v].Nodup ∧
    Complex.normSq (1-v) = 2 ∧ Complex.normSq (1+v) = 2 ∧
    Complex.normSq (1-(-1)) = 4 ∧ Complex.normSq (v-(-v)) = 4 := by
  have h1 : Complex.I ≠ 1 := by intro e; have := congrArg Complex.im e; simp at this
  have h2 : Complex.I ≠ -1 := by intro e; have := congrArg Complex.im e; simp at this
  have h3 : Complex.I ≠ -Complex.I := by intro e; have := congrArg Complex.im e; norm_num at this
  have h4 : (1:ℂ) ≠ -Complex.I := by intro e; have := congrArg Complex.im e; norm_num at this
  rcases h with rfl|rfl <;>
    norm_num [Complex.normSq_apply,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3,h4]

theorem forced {z : ℝ → Triad} {p : ℝ → ℂ} (zc : ContinuousOn z arc)
    (pc : ContinuousOn p arc) (op : ∀ t ∈ arc, optimal (z t) (p t))
    (reg : ∀ t ∈ arc, plus (z t) ≠ minus (z t))
    (exchange : bearing (z 1) (p 1) = -bearing (z 0) (p 0)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ s : ℝ, s ≠ 0 ∧
      bearing (z t) (p t) / bearing (z 0) (p 0) = s * Complex.I ∧
      shape (z t) / shape (z 0) = - (s:ℂ)^2 ∧
      (unit (bearing (z t) (p t) / bearing (z 0) (p 0)) = Complex.I ∨
       unit (bearing (z t) (p t) / bearing (z 0) (p 0)) = -Complex.I) := by
  have dc : ContinuousOn (fun t => bearing (z t) (p t)) arc := by
    have cm : ContinuousOn (fun t => Graph.mean (z t)) arc := by
      unfold Graph.mean Graph.total
      fun_prop
    have cb : ContinuousOn (fun t => b (z t)) arc := by
      unfold b
      fun_prop
    exact (pc.sub cm).div cb (fun t h => ((regular _).mp (reg t h)).2)
  obtain ⟨t,h,s,n,e⟩ := quarter dc (fun t h => bearing_ne (op t h) (reg t h)) exchange
  have h0 : (0:ℝ) ∈ arc := ⟨le_rfl,zero_le_one⟩
  have ht : t ∈ arc := ⟨h.1.le,h.2.le⟩
  refine ⟨t,h,s,n,e,?_,compass n e⟩
  rw [← relative_sq (op 0 h0) (reg 0 h0) (op t ht) (reg t ht),e,mul_pow,Complex.I_sq]
  ring

theorem exchange_bearing {x y : Triad} {p q ρ : ℂ}
    (rel : ∀ j, y j = ρ * x j) (nz : ρ ≠ 0)
    (swap : q - Graph.mean y = ρ * (-1:ℂ) * (p - Graph.mean x)) :
    bearing y q = -bearing x p := by
  have hb : b y = ρ * b x := by simp only [b,rel]; ring
  rw [bearing,bearing,swap,hb,show ρ * (-1:ℂ) * (p - Graph.mean x) =
    ρ * (-(p - Graph.mean x)) by ring,mul_div_mul_left _ _ nz,neg_div]

#print axioms forced
#print axioms square
end TriOctagon.OriginQuarter
