module

public import TriOctagon.ZStep

/-! Exact CZ-03 reference coordinates, schedule constants and closed perturbation box. -/
@[expose] public section
namespace TriOctagon.ZSeed
open Boxes Enclose ZInterval Turning

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def decimal (n : ℤ) : Box := ⟨n*10^18,(n+1)*10^18⟩

def ctB := decimal 743839173615
theorem ct_bound : In ctB (Real.cos 0.732) := by
  have h := Real.abs_cos_sub_sum_range_le (show |(0.732:ℝ)| ≤ 1 by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  norm_num [In,S,ctB,decimal]
  constructor <;> linarith [abs_le.mp h]

def stB := decimal 668358649075
theorem st_bound : In stB (Real.sin 0.732) := by
  have h := Real.abs_sin_sub_sum_range_le (show |(0.732:ℝ)| ≤ 1 by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  norm_num [In,S,stB,decimal]
  constructor <;> linarith [abs_le.mp h]

def decayB := decimal 943933084889
theorem decay_bound : In decayB (Real.exp (-0.0577)) := by
  have h := Real.exp_bound (show |(-0.0577:ℝ)| ≤ 1 by norm_num) (show 0 < (10:ℕ) by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  norm_num [In,S,decayB,decimal]
  constructor <;> linarith [abs_le.mp h]

noncomputable def sqrtTwo : ℝ := (Real.sqrt 2)
def sqrtTwoB : Box := (root (int 2))
theorem sqrtTwo_bound : In sqrtTwoB sqrtTwo := by
    unfold sqrtTwo sqrtTwoB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (radical (exactInt 2) (by decide +kernel))

noncomputable def sqrtThree : ℝ := (Real.sqrt 3)
def sqrtThreeB : Box := (root (int 3))
theorem sqrtThree_bound : In sqrtThreeB sqrtThree := by
    unfold sqrtThree sqrtThreeB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (radical (exactInt 3) (by decide +kernel))

noncomputable def a : ℝ := ((1-(sqrtTwo/2))/2)
def aB : Box := (over (minus (int 1) (over sqrtTwoB 2)) 2)
theorem a_bound : In aB a := by
    unfold a aB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (((exactInt 1).sub (sqrtTwo_bound.div (show (0:ℤ) < 2 by decide))).div (show (0:ℤ) < 2 by decide))

noncomputable def h : ℝ := ((sqrtTwo-1)/2)
def hB : Box := (over (minus sqrtTwoB (int 1)) 2)
theorem h_bound : In hB h := by
    unfold h hB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      ((sqrtTwo_bound.sub (exactInt 1)).div (show (0:ℤ) < 2 by decide))

noncomputable def rad : ℝ := (sqrtThree/6)
def radB : Box := (over sqrtThreeB 6)
theorem rad_bound : In radB rad := by
    unfold rad radB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (sqrtThree_bound.div (show (0:ℤ) < 6 by decide))

noncomputable def shift : ℝ := ((4635/10000)*(Real.cos 0.732))
def shiftB : Box := (times (over (int 4635) 10000) ctB)
theorem shift_bound : In shiftB shift := by
    unfold shift shiftB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (((exactInt 4635).div (show (0:ℤ) < 10000 by decide)).mul ct_bound)

noncomputable def u : ℝ := (2*(((sqrtThree*a)/6)-shift))
def uB : Box := (times (int 2) (minus (over (times sqrtThreeB aB) 6) shiftB))
theorem u_bound : In uB u := by
    unfold u uB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      ((exactInt 2).mul (((sqrtThree_bound.mul a_bound).div (show (0:ℤ) < 6 by decide)).sub shift_bound))

noncomputable def v : ℝ := ((-a)-(sqrtThree/9))
def vB : Box := (minus (neg aB) (over sqrtThreeB 9))
theorem v_bound : In vB v := by
    unfold v vB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      ((negative a_bound).sub (sqrtThree_bound.div (show (0:ℤ) < 9 by decide)))

noncomputable def w : ℝ := (2*((((2*h)+(1/2))/3)-shift))
def wB : Box := (times (int 2) (minus (over (plus (times (int 2) hB) (over (int 1) 2)) 3) shiftB))
theorem w_bound : In wB w := by
    unfold w wB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      ((exactInt 2).mul (((((exactInt 2).mul h_bound).add ((exactInt 1).div (show (0:ℤ) < 2 by decide))).div (show (0:ℤ) < 3 by decide)).sub shift_bound))

noncomputable def bSq : ℝ := ((u^2)+(v^2))
def bSqB : Box := (plus (sq uB) (sq vB))
theorem bSq_bound : In bSqB bSq :=
  (u_bound.pow2.add v_bound.pow2)

noncomputable def bPerp : ℝ := (Real.sqrt bSq)
def bPerpB : Box := (root bSqB)
theorem bPerp_bound : In bPerpB bPerp :=
  (radical bSq_bound (by decide +kernel))

noncomputable def disc : ℝ := (81-(4*(bSq+(w^2))))
def discB : Box := (minus (int 81) (times (int 4) (plus bSqB (sq wB))))
theorem disc_bound : In discB disc := by
    unfold disc discB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      ((exactInt 81).sub ((exactInt 4).mul (bSq_bound.add w_bound.pow2)))

noncomputable def major : ℝ := (Real.sqrt ((9+(Real.sqrt disc))/2))
def majorB : Box := (root (over (plus (int 9) (root discB)) 2))
theorem major_bound : In majorB major := by
    unfold major majorB
    simpa only [Int.cast_ofNat,Int.cast_one] using
      (radical (((exactInt 9).add (radical disc_bound (by decide +kernel))).div (show (0:ℤ) < 2 by decide)) (by decide +kernel))

noncomputable def invB : ℝ := (bPerp)⁻¹
def invBB : Box := (invert bPerpB)
theorem invB_bound : In invBB invB :=
  (reciprocal bPerp_bound (by decide +kernel))

noncomputable def invX : ℝ := (major)⁻¹
def invXB : Box := (invert majorB)
theorem invX_bound : In invXB invX :=
  (reciprocal major_bound (by decide +kernel))

noncomputable def invBoth : ℝ := ((major*bPerp))⁻¹
def invBothB : Box := (invert (times majorB bPerpB))
theorem invBoth_bound : In invBothB invBoth :=
  (reciprocal (major_bound.mul bPerp_bound) (by decide +kernel))

noncomputable def x₀ : ℝ := (((-major)*v)*invB)
def x₀B : Box := (times (times (neg majorB) vB) invBB)
theorem x₀_bound : In x₀B x₀ :=
  (((negative major_bound).mul v_bound).mul invB_bound)

noncomputable def x₁ : ℝ := ((major*u)*invB)
def x₁B : Box := (times (times majorB uB) invBB)
theorem x₁_bound : In x₁B x₁ :=
  ((major_bound.mul u_bound).mul invB_bound)

noncomputable def y₀ : ℝ := (((-w)*u)*invBoth)
def y₀B : Box := (times (times (neg wB) uB) invBothB)
theorem y₀_bound : In y₀B y₀ :=
  (((negative w_bound).mul u_bound).mul invBoth_bound)

noncomputable def y₁ : ℝ := (((-w)*v)*invBoth)
def y₁B : Box := (times (times (neg wB) vB) invBothB)
theorem y₁_bound : In y₁B y₁ :=
  (((negative w_bound).mul v_bound).mul invBoth_bound)

noncomputable def y₂ : ℝ := (bPerp*invX)
def y₂B : Box := (times bPerpB invXB)
theorem y₂_bound : In y₂B y₂ :=
  (bPerp_bound.mul invX_bound)

def initial : V :=
  ((pad x₀B,pad y₀B),(pad x₁B,pad y₁B),(pad (int 0),pad y₂B))

noncomputable def refX (i : ZMod 3) : ℝ := if i = 0 then x₀ else if i = 1 then x₁ else 0
noncomputable def refY (i : ZMod 3) : ℝ := if i = 0 then y₀ else if i = 1 then y₁ else y₂
def Near (q : Native.State 3) := ∀ i,
  |(q i).re - refX i| ≤ 1/10^8 ∧ |(q i).im - refY i| ≤ 1/10^8

theorem start {q : Native.State 3} (hq : Near q) : Covers (unpack initial) q := by
  intro i
  rcases three i with rfl|rfl|rfl
  · exact ⟨nearby x₀_bound (hq 0).1,nearby y₀_bound (hq 0).2⟩
  · exact ⟨nearby x₁_bound (hq 1).1,nearby y₁_bound (hq 1).2⟩
  · exact ⟨nearby (by simpa using exactInt 0 : In (int 0) 0) (hq 2).1,nearby y₂_bound (hq 2).2⟩

end TriOctagon.ZSeed
