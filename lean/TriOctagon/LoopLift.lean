module

public import TriOctagon.Equivariance
public import TriOctagon.Magnetic
public import TriOctagon.RealClosure

/-! GM05. The uniform source actuation is an additional rule. The native
observation alone has no such output port. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Loops
open Shell Equivariance Readouts

def W (x : Triad) := T (channels x)
def common (b : ℝ) : Point := (b,b,b)
def lift (a : ℝ) (w : Point) : Point :=
  (a/3*(-w.1-Real.sqrt 3*w.2.1),a/3*(2*w.1),a/3*(-w.1+Real.sqrt 3*w.2.1))
def energy (L : ℝ) (j : Point) := L/2*dot j j
def jump (a : ℝ) (j u v : Point) := j + lift a (v-u)

private theorem h3 : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)

theorem horizontal (x : Triad) : (W x).2.2 = 0 := rfl

theorem right {w : Point} (hw : w.2.2 = 0) (a : ℝ) : T (lift a w) = a • w := by
  simp [T,lift,Prod.ext_iff,hw]
  constructor
  · ring
  · linear_combination a*w.2.1/3*h3

theorem mean_zero (a : ℝ) (w : Point) : total (lift a w) = 0 := by
  simp [lift,total]
  ring

theorem left (j : Point) : lift 1 (T j) = j - common (total j/3) := by
  simp [lift,T,Prod.ext_iff,total,common]
  exact ⟨by linear_combination (j.1-j.2.2)/6*h3,by ring,
    by linear_combination (j.2.2-j.1)/6*h3⟩

theorem family {w : Point} (hw : w.2.2 = 0) (a : ℝ) (j : Point) :
    T j = a • w ↔ ∃! b : ℝ, j = lift a w + common b := by
  have hc (b) : T (common b) = 0 := (kernel _).mpr ⟨b,rfl⟩
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (kernel (j-lift a w)).mp (by rw [map_sub,h,right hw,sub_self])
    have he : j = lift a w + common b := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hb
    refine ⟨b,he,fun d hd => ?_⟩
    exact congrArg Prod.fst (add_left_cancel (hd.symm.trans he))
  · rintro ⟨b,rfl,_⟩
    rw [map_add,right hw,hc,add_zero]

theorem split {w : Point} (hw : w.2.2 = 0) (L a b : ℝ) :
    energy L (lift a w + common b) = L*a^2/3 * dot w w + 3*L/2*b^2 := by
  simp [energy,dot,lift,common,hw]
  linear_combination L*a^2*w.2.1^2/9*h3

theorem minimum {w : Point} (hw : w.2.2 = 0) {L : ℝ} (hL : 0 < L) (a : ℝ)
    {j : Point} (hj : T j = a • w) :
    energy L (lift a w) ≤ energy L j ∧
    (energy L (lift a w) = energy L j ↔ j = lift a w) := by
  obtain ⟨b,rfl,_⟩ := (family hw a j).mp hj
  have he := split hw L a 0
  rw [show common 0 = 0 from rfl,add_zero] at he
  constructor
  · rw [he,split hw]
    nlinarith [mul_nonneg hL.le (sq_nonneg b)]
  · constructor
    · intro h
      rw [he,split hw] at h
      have hb : b = 0 := by
        by_contra ne
        nlinarith [mul_pos hL (sq_pos_of_ne_zero ne)]
      rw [hb,show common 0 = 0 from rfl,add_zero]
    · intro h
      rw [h]

theorem mismatch (a : ℝ) (j u v : Point) :
    jump a j u v - lift a v = j - lift a u ∧ total (jump a j u v) = total j := by
  simp [jump,total,lift,Prod.ext_iff]
  exact ⟨⟨by ring,by ring,by ring⟩,by ring⟩

theorem visible (a : ℝ) (j u v : Point) (hu : u.2.2 = 0) (hv : v.2.2 = 0) :
    T (jump a j u v) - a • v = T j - a • u := by
  simpa only [map_sub,right hu,right hv] using congrArg T (mismatch a j u v).1

theorem offset (a b : ℝ) (u v : Point) :
    jump a (lift a u + common b) u v = lift a v + common b := by
  have h := (mismatch a (lift a u + common b) u v).1
  rw [add_sub_cancel_left,sub_eq_iff_eq_add,add_comm (common b) (lift a v)] at h
  exact h

theorem reverse (a b L : ℝ) {w : Point} (hw : w.2.2 = 0) :
    let j := lift a w + common b
    jump a j w (-w) = -j + common (2*b) ∧ energy L (jump a j w (-w)) = energy L j := by
  dsimp only
  rw [offset]
  constructor
  · simp [lift,common,Prod.ext_iff]
    exact ⟨by ring,by ring,by ring⟩
  · rw [split hw,split (w := -w) (by simp [hw])]
    simp [dot]

theorem changed_offset (a b d L : ℝ) {w : Point} (hw : w.2.2 = 0) :
    energy L (lift a w + common (b+d)) - energy L (lift a w + common b) =
      3*L*b*d+3*L/2*d^2 := by
  rw [split hw,split hw]
  ring

def launch (a : ℝ) : Point := (a*Real.sqrt 3/600000000) • ((-28501,2,28499) : Point)

theorem empty_jump (a : ℝ) (v : Point) : jump a 0 0 v = lift a v := by simp [jump]

theorem fourier (a : ℝ) :
    W Magnetic.input = 0 ∧
    jump a 0 (W Magnetic.input) (W (Bearings.phaseStep Magnetic.input)) = launch a := by
  have h0 : W Magnetic.input = 0 := by
    rw [W,(readouts _).1,Magnetic.silent.1,Magnetic.silent.2.1]
    rfl
  have he : Bearings.phaseStep Magnetic.input = Magnetic.endpoint :=
    Magnetic.native_step (1/300)
  refine ⟨h0,?_⟩
  rw [h0,empty_jump,he,W,(readouts _).1,Magnetic.exposed.1,Magnetic.exposed.2.1]
  simp [lift,launch,Prod.ext_iff]
  exact ⟨by ring,by ring,by ring⟩

theorem conjugate (a : ℝ) :
    let x := mirror Magnetic.input
    jump a 0 (W x) (W (Bearings.phaseStep x)) = -launch a := by
  have hm (y : Triad) : W (mirror y) = -W y := by
    rw [W,W,(readouts _).1,(readouts _).1,(mirror_signed _).1,(mirror_signed _).2.1]
    simp
  have hs : Bearings.phaseStep (mirror Magnetic.input) = mirror (Bearings.phaseStep Magnetic.input) :=
    NPC.flip_step _
  dsimp only
  rw [hs,hm,hm,← (fourier a).2]
  simp [jump,lift,Prod.ext_iff]
  exact ⟨by ring,by ring,by ring⟩

theorem launch_cost (a L : ℝ) :
    energy L (launch a) = 270750001/40000000000000000*L*a^2 ∧
    energy L (-launch a) = energy L (launch a) := by
  simp [energy,dot,launch]
  linear_combination 270750001/120000000000000000*L*a^2*h3

end TriOctagon.Loops
