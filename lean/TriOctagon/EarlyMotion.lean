module

public import TriOctagon.Motion
public import TriOctagon.SpeedChain
public import TriOctagon.FadingDrive

/-! SIM01 exact-real reading of the three ordered update loops.
A gate-eligible draw is a supplied real number, without an RNG model. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EarlyMotion

variable {n : ℕ} {α : Type*}

def sweep (row : Fin n → (Fin n → α) → α) (x : Fin n → α) : ℕ → Fin n → α
  | 0 => x
  | t+1 =>
    let y := sweep row x t
    if h : t < n then Function.update y ⟨t,h⟩ (row ⟨t,h⟩ y) else y

variable (row : Fin n → (Fin n → α) → α) (x : Fin n → α)

theorem unread (t : ℕ) (i : Fin n) (h : t ≤ i.val) : sweep row x t i = x i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < n := by omega
    have hn : i ≠ (⟨t,ht⟩ : Fin n) := by intro he; have := congrArg Fin.val he; simp at this; omega
    simp [sweep,ht,hn,ih (by omega)]

theorem written (t : ℕ) (i : Fin n) (h : i.val < t) :
    sweep row x t i = row i (sweep row x i.val) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hi : i.val = t
    · subst t
      simp [sweep,i.isLt]
    · have hj : i.val < t := by omega
      by_cases ht : t < n
      · have hn : i ≠ (⟨t,ht⟩ : Fin n) := fun he => hi (congrArg Fin.val he)
        simp [sweep,ht,hn,ih hj]
      · simp [sweep,ht,ih hj]

theorem current (i j : Fin n) :
    sweep row x i.val j = if j < i then sweep row x n j else x j := by
  split
  · rename_i h; rw [written row x i.val j h,written row x n j j.isLt]
  · rename_i h; exact unread row x _ _ (le_of_not_gt h)

theorem damping {u : ℝ} (h : u ≠ 0) : |Speed.d u| < |u| := by
  have hu := abs_pos.mpr h
  have hb : 1 < Speed.b |u| := by
    unfold Speed.b
    linarith [Real.log_pos (show 1 < 1+|u| by linarith)]
  rw [Speed.d,abs_div,abs_of_pos (show 0 < Speed.b |u| by linarith)]
  exact div_lt_self hu hb

def centred (L z : ℝ) := z - L * ⌊(z+L/2)/L⌋

abbrev ABody := (Fin 2 → ℝ) × (Fin 2 → ℝ)
abbrev AState := Fin 3 → ABody
def diffA (y : AState) (i j : Fin 3) (k : Fin 2) :=
  centred 2 ((y j).1 k - (y i).1 k)
def forceA (y : AState) (i : Fin 3) (k : Fin 2) :=
  ∑ j ∈ Finset.univ.erase i,
    diffA y i j k / (Real.sqrt (∑ l, (diffA y i j l)^2) + 1/1000)
def rowA (step : ℕ) (i : Fin 3) (y : AState) : ABody :=
  let v (k : Fin 2) := Speed.d ((y i).2 k + Fading.H (step/20)*forceA y i k/20)
  (fun k => centred 2 ((y i).1 k + v k/20),v)
def advanceA (step : ℕ) (x : AState) := sweep (rowA step) x 3

theorem carriedA (step : ℕ) (x : AState) (i : Fin 3) (k : Fin 2) :
    let y := sweep (rowA step) x i.val
    let z := advanceA step x
    (z i).2 k = Speed.d ((x i).2 k + Fading.H (step/20)*forceA y i k/20) ∧
    (z i).1 k = centred 2 ((x i).1 k + (z i).2 k/20) := by
  dsimp only [advanceA]
  rw [written _ _ _ _ i.isLt]
  simp only [rowA,unread _ _ _ i le_rfl,and_self]

abbrev Body := Motion.Vector × Motion.Vector × Bool
abbrev State := Fin 8 → Body
def velocity (x : State) : Motion.System := fun i => (x i).2.1
def centroid (x : State) (k : Fin 3) := (∑ j, (x j).1 k)/8
def gap (x : State) (i : Fin 8) (k : Fin 3) := centred 10 (centroid x k - (x i).1 k)

def mode (C : Bool) (G draw : ℝ) (old : Bool) :=
  if C then if G > 1/2 ∧ draw < 1/100 then !old else old else false

theorem gate (v : Motion.System) :
    Speed.gain v > 1/2 ↔ Speed.amount v < 1 := by
  rw [Speed.gain,gt_iff_lt,lt_div_iff₀ (by linarith [Speed.amount_nn v])]
  constructor <;> intro h <;> linarith

theorem closed {v : Motion.System} (h : 1 ≤ Speed.amount v) (d : ℝ) (b : Bool) :
    mode true (Speed.gain v) d b = b := by
  simp only [mode,gate]
  simp [not_lt.mpr h]

theorem switched {v : Motion.System} (h : Speed.amount v < 1) {d : ℝ} (b : Bool) :
    mode true (Speed.gain v) d b = !b ↔ d < 1/100 := by
  simp only [mode,gate]
  cases b <;> simp [h]

structure Input where
  C : Bool
  frame : ℕ
  draw : Fin 8 → ℝ

def rowB (u : Input) (v : Motion.System) (i : Fin 8) (y : State) : Body :=
  let G := Speed.gain v
  let b := mode u.C G (u.draw i) (y i).2.2
  let impulse := Motion.kick G (Fading.H (u.frame/10)) (fun _ => b) (gap y) i
  let w := Motion.rpco ((y i).2.1 + impulse)
  (fun k => Motion.wrap ((y i).1 k + w k/10),w,b)

def before (u : Input) (x : State) (i : Fin 8) := sweep (rowB u (velocity x)) x i.val
def advanceB (u : Input) (x : State) := sweep (rowB u (velocity x)) x 8
def modes (u : Input) (x : State) (i : Fin 8) :=
  mode u.C (Speed.gain (velocity x)) (u.draw i) (x i).2.2
def impulses (u : Input) (x : State) :=
  Motion.kick (Speed.gain (velocity x)) (Fading.H (u.frame/10)) (modes u x)
    (fun i => gap (before u x i) i)

theorem centres (u : Input) (x : State) (i : Fin 8) (k : Fin 3) :
    centroid (before u x i) k =
      (∑ j, if j < i then (advanceB u x j).1 k else (x j).1 k)/8 := by
  unfold centroid before advanceB
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [current]
  split <;> rfl

theorem carried (u : Input) (x : State) (i : Fin 8) :
    advanceB u x i =
      let v := Motion.update (velocity x) (impulses u x) i
      (fun k => Motion.wrap ((x i).1 k + v k/10),v,modes u x i) := by
  rw [advanceB,written _ _ _ _ i.isLt]
  unfold rowB
  rw [unread _ _ _ i le_rfl]
  rfl

theorem stored (u : Input) (x : State) :
    velocity (advanceB u x) = Motion.update (velocity x) (impulses u x) := by
  funext i
  rw [velocity,carried]

theorem discrepancy (u : Input) (x : State) (i : Fin 8) (k : Fin 3) :
    let z := advanceB u x
    (z i).1 k - (x i).1 k = velocity z i k/10 -
      10 * ⌊((x i).1 k + velocity z i k/10)/10⌋ := by
  dsimp only
  rw [stored,carried]
  exact Motion.seam _ _

theorem fixed_offsets (p q a b : Motion.Vector) :
    (p+a)-(p+b) = (q+a)-(q+b) := by abel

theorem representatives (p : ℝ) :
    0 ≤ Motion.wrap p ∧ Motion.wrap p < 10 ∧
    -1 ≤ centred 2 p ∧ centred 2 p < 1 ∧
    -5 ≤ centred 10 p ∧ centred 10 p < 5 := by
  have hm (L : ℝ) (h : 0 < L) :
      -L/2 ≤ centred L p ∧ centred L p < L/2 := by
    have hl := (le_div_iff₀ h).mp (Int.floor_le ((p+L/2)/L))
    have hu := (div_lt_iff₀ h).mp (Int.lt_floor_add_one ((p+L/2)/L))
    unfold centred
    constructor <;> linarith
  have h₂ := hm 2 (by norm_num)
  have h₁₀ := hm 10 (by norm_num)
  unfold Motion.wrap
  have h := Int.floor_le (p/10)
  have h' := Int.lt_floor_add_one (p/10)
  exact ⟨by linarith,by linarith,by linarith [h₂.1],by linarith [h₂.2],
    by linarith [h₁₀.1],by linarith [h₁₀.2]⟩

theorem actual_work (u : Input) (x : State) :
    let v := velocity x
    let f := impulses u x
    Motion.kinetic (velocity (advanceB u x)) - Motion.kinetic v =
      (∑ i, Motion.dot (v i) (f i)) + (∑ i, Motion.sq (f i))/2 -
        ∑ i, Motion.loss (v i + f i) := by
  rw [stored]
  exact Motion.balance _ _

theorem kick_bound (u : Input) (x : State) (i : Fin 8) :
    Speed.norm (impulses u x i) ≤
      0.1 * Speed.gain (velocity x) * |Fading.H (u.frame/10)| := by
  let a := 0.1 * Speed.gain (velocity x)
  let h := Fading.H (u.frame/10)
  let d := gap (before u x i) i
  let s : ℝ := if modes u x i then -1 else 1
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  have ha : 0 < a := mul_pos (by norm_num) (Speed.gain_pos _)
  have he : impulses u x i = (a*h) • ((s / (Speed.norm d + 0.01)) • d) := by
    funext k
    simp only [impulses,Motion.kick,Pi.smul_apply,smul_eq_mul,s,d,a,h,Speed.norm,Speed.sq,Motion.sq]
    ring
  rw [he,Speed.norm_scale,abs_mul,abs_of_pos ha]
  exact mul_le_of_le_one_right (by positivity) (Speed.geometry_bound d s hs).le

theorem next_centre (u : Input) (x : State) (k : Fin 3) :
    centroid (before u x 1) k - centroid x k =
      ((advanceB u x 0).1 k - (x 0).1 k)/8 := by
  rw [centres,centroid]
  norm_num [Fin.sum_univ_succ]
  ring

end TriOctagon.EarlyMotion
