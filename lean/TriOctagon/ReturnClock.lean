module

public import TriOctagon.FadingDrive
public import TriOctagon.ZInterval

/-! The exact CA04 forcing clock. Certify a single tick at full integer
precision, then use binary addition chains for arbitrary frame indices. -/
@[expose] public section
namespace TriOctagon.ReturnClock
open Boxes

structure Tick where
  decay : Box
  cosine : Box
  sine : Box

def cell (z : ℤ) : Box := ⟨z,z+1⟩
def origin : Tick := ⟨int 1,int 1,int 0⟩
def unit : Tick := ⟨cell 990049833749168053573905977180,
  cell 995004165278025766095561987803,cell 99833416646828152306814198410⟩

def add (u v : Tick) : Tick :=
  ⟨times u.decay v.decay,
   minus (times u.cosine v.cosine) (times u.sine v.sine),
   plus (times u.sine v.cosine) (times u.cosine v.sine)⟩

def binary : ℕ → ℕ → Tick
  | 0, _ => origin
  | m+1, n =>
    let t := binary m (n/2)
    let t₂ := add t t
    if n % 2 = 0 then t₂ else add t₂ unit

def tick (n : ℕ) := binary (n.log2+1) n

def forcing (t : Tick) : Box :=
  let p := ZInterval.power t.decay
  plus (plus (plus (times (times (int 2) (p 5)) t.cosine) (times (p 3) t.sine))
      (times (over (int 3) 2) (p 7))) (p 4)

def k (n : ℕ) : Box := over (forcing (tick n)) 320

def Represents (t : Tick) (n : ℕ) :=
  In t.decay (Real.exp (-(n:ℝ)/100)) ∧ In t.cosine (Real.cos (n/10)) ∧
  In t.sine (Real.sin (n/10))

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem unit_bound : Represents unit 1 := by
  refine ⟨?_,?_,?_⟩
  · have h := Real.exp_bound (show |(-1/100:ℝ)| ≤ 1 by norm_num) (show 0 < (13:ℕ) by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    norm_num [In,S,unit,cell]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  · have h := Real.abs_cos_sub_sum_range_le (show |(1/10:ℝ)| ≤ 1 by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    norm_num [In,S,unit,cell]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  · have h := Real.abs_sin_sub_sum_range_le (show |(1/10:ℝ)| ≤ 1 by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    norm_num [In,S,unit,cell]
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem Represents.add {u v : Tick} {a b : ℕ} (hu : Represents u a) (hv : Represents v b) :
    Represents (ReturnClock.add u v) (a+b) := by
  unfold Represents
  rw [Nat.cast_add,neg_add,add_div,add_div,Real.exp_add,Real.cos_add,Real.sin_add]
  exact ⟨hu.1.mul hv.1,(hu.2.1.mul hv.2.1).sub (hu.2.2.mul hv.2.2),
    (hu.2.2.mul hv.2.1).add (hu.2.1.mul hv.2.2)⟩

theorem binary_bound (m n : ℕ) (h : n < 2^m) : Represents (binary m n) n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    rw [hn]
    simp [Represents,binary,origin,In,int]
  | succ m ih =>
    rw [pow_succ] at h
    have hh := ih (n/2) (by omega)
    rw [binary]
    split
    · convert hh.add hh using 1
      omega
    · convert (hh.add hh).add unit_bound using 1
      omega

theorem tick_bound (n : ℕ) : Represents (tick n) n := by
  apply binary_bound
  by_cases h : n = 0
  · rw [h]; positivity
  · exact (Nat.log2_lt h).mp (by omega)

theorem forcing_bound (n : ℕ) : In (forcing (tick n)) (Fading.H (n/10)) := by
  obtain ⟨hd,hc,hs⟩ := tick_bound n
  have hp (j : ℕ) := ZInterval.pow hd j
  have h := ((((exactInt 2).mul (hp 5)).mul hc).add ((hp 3).mul hs)).add
      (((exactInt 3).div (show (0:ℤ) < 2 by decide)).mul (hp 7))
  have b := h.add (hp 4)
  push_cast at b
  unfold forcing Fading.H
  dsimp only
  convert b using 1
  simp only [← Real.exp_natCast_mul]
  push_cast
  ring_nf

theorem at_frame (n : ℕ) : In (k n) (Fading.H (n/10)/320) := by
  simpa only [Int.cast_ofNat,k] using
    (forcing_bound n).div (show (0:ℤ) < 320 by decide)

end TriOctagon.ReturnClock
