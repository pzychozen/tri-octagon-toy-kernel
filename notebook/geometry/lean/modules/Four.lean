import Origins

/-! Two pairs in one drawing without folding either face. -/
noncomputable section
namespace TriOctagon.FirstFour
open Native Readouts VesicaOrigins OneTick Magnetic Alternating Native309
open scoped ComplexConjugate

def shiftUp : ℂ := ⟨0,Real.sqrt 3/6⟩
def frame : ℂ := ⟨-1/2,-Real.sqrt 3/6⟩
def upper := move nextG frame shiftUp

theorem conjugate_score (z : Triad) : areaMean (mirror z) = areaMean z := by
  unfold areaMean
  rw [(mirror_squared z).2.2.1]
  simp [chiralSq,cA,cB,cC,mirror,area_conj]

theorem opposite (z : Triad) (o : ℂ) :
    optimal (mirror z) (conj o) ↔ optimal z o := by
  have h : view (mirror z) (conj o) = mirror (view z o) := by
    funext i; simp [mirror,view]
  rw [optimal,h,(mirror_squared _).2.2.1,conjugate_score]
  rfl

theorem above (z : Triad) (h : 0 < (Graph.mean z).im)
    (b : Complex.normSq (delta z) < (Graph.mean z).im^4) :
    0 < (plus z).im ∧ 0 < (minus z).im := by
  rw [← spread_square,map_pow] at b
  have c : Complex.normSq (offset z) < (Graph.mean z).im ^ 2 := by
    apply lt_of_not_ge
    intro he
    apply b.not_ge
    exact le_trans (le_of_eq (by ring : (Graph.mean z).im^4 = ((Graph.mean z).im^2)^2))
      (pow_le_pow_left₀ (sq_nonneg _) he 2)
  rw [Complex.normSq_apply] at c
  simp only [plus,minus,Complex.add_im,Complex.sub_im]
  constructor <;> nlinarith [sq_nonneg (offset z).re]

theorem margin : 0 < (Graph.mean upper).im ∧
    Complex.normSq (delta upper) < (Graph.mean upper).im^4 := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num [upper,move,nextG,gainG,frame,shiftUp,input,Graph.mean,Graph.total,
            delta,bilinear,hz,ho,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
            sq]
  ring_nf
  constructor
  · positivity
  · norm_num [show Real.sqrt 3^8 = 81 by rw [show (8:ℕ)=2*4 by decide,pow_mul,hs];norm_num,
              show Real.sqrt 3^6 = 27 by rw [show (6:ℕ)=2*3 by decide,pow_mul,hs];norm_num,
              show Real.sqrt 3^4 = 9 by rw [show (4:ℕ)=2*2 by decide, pow_mul,hs];norm_num,hs]

theorem pair_above : 0 < (plus upper).im ∧ 0 < (minus upper).im := above _ margin.1 margin.2

theorem separate : plus upper ≠ minus upper := by
  have h1 : frame ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [frame] at this
  have f (j k : ZMod 3) : d2 upper j k = Complex.normSq frame * d2 nextG j k := by
    unfold d2 upper move
    rw [add_sub_add_right_eq_sub,← mul_sub,map_mul]
  intro bad
  have h := ((merger _).mp bad).1
  rw [f,f] at h
  exact unequal_first.ne (mul_left_cancel₀ (fun he => h1 (Complex.normSq_eq_zero.mp he)) h)

theorem full :
    let p := plus upper
    let q := minus upper
    [p,q,conj p,conj q].Nodup ∧
    ∀ o, (optimal upper o ∨ optimal (mirror upper) o) ↔ o ∈ [p,q,conj p,conj q] := by
  dsimp only
  have pos := pair_above
  have avoid (a b : ℂ) (ha : 0 < a.im) (hb : 0 < b.im) : a ≠ conj b := by
    intro h
    rw [h,Complex.conj_im] at ha
    linarith
  have e := separate
  have d := (two_origins upper (fun h => e ((merger _).mpr h))).2
  constructor
  · simp [e,avoid _ _ pos.1 pos.1,avoid _ _ pos.1 pos.2,
          avoid _ _ pos.2 pos.1,avoid _ _ pos.2 pos.2]
    intro h
    apply e
    simpa using congrArg (starRingEnd ℂ) h
  · intro o
    have j := opposite upper (conj o)
    rw [starRingEnd_self_apply] at j
    rw [j,d,d]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    have r (a : ℂ) : conj o = a ↔ o = conj a := by
      constructor <;> intro h <;> simpa using congrArg (starRingEnd ℂ) h
    rw [r,r,or_assoc]

theorem registered (u : Wells 3) (m μ : ℝ) :
    move (F (paper u m μ) input) frame shiftUp = upper ∧
    move (F (paper u m μ) (mirror input)) (conj frame) (conj shiftUp) = mirror upper := by
  rw [F_mirror,first_step]
  refine ⟨rfl,?_⟩
  funext j
  simp [move,upper,mirror]

end TriOctagon.FirstFour
