module

public import TriOctagon.Fusion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Conditional on the selected graph, incoming distances and frequency catalogue.
Frequencies and distances are held fixed in each amplitude calculation. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Fusion
open Real

variable {n m : ℕ}

def meanShift (N : Graph n) (X : Values n) (i : Fin n) :=
  (∑ j ∈ N i, (X j-X i)) / ((N i).card:ℝ)

def moved (N : Graph n) (X : Values n) : Values n := fun i =>
  let e := meanShift N X i
  X i + 0.05*e + 0.15*tanh e

def drive (t : ℝ) := 2*exp (-t/2)*cos t + exp (-0.3*t)*sin t +
  1.5*exp (-0.7*t) + exp (-0.4*t)

def prescribed (p : ℕ) := 1 + 0.05*drive p / 4.500000000001
def sine (p : ℕ) (ω : ℝ) := 1 + 0.01*sin (2*π*ω*p)
def threshold : ℝ := 1/10^10
def φ := (1+Real.sqrt 5)/2
def offsets : Finset ℤ := {-2,-1,1,2}

def targets (f : Values m) (u v : ℝ) :=
  if 0.01 < |u-v| then
    (∑ q ∈ offsets, exp (-5*(log (u/v)-log (φ^q))^2)) +
    (∑ j : Fin m,
      ((if |u+v-f j| / f j < 0.2 then (0.5:ℝ) else 0) +
       (if abs (abs (u-v)-f j) / f j < 0.2 then (0.5:ℝ) else 0)))
  else 0

def response (G : Finset (Fin n)) (u : Values n) (R : Values n) := ∑ j ∈ G, u j * R j
def normalize (G : Finset (Fin n)) (u : Values n) : Values n :=
  fun j => u j / (∑ k ∈ G, u k)

def exchange (G : Finset (Fin n)) (R : Values n) (i : Fin n)
    (W additions : Values n) (osc : ℝ) :=
  (R i + 0.15*(response G W R - R i))*osc + response G additions R

private theorem response_lin (G : Finset (Fin n)) (u X Y : Values n) (a b : ℝ) :
    response G u (fun j => a*X j + b*Y j) = a*response G u X + b*response G u Y := by
  simp only [response,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exchange_lin (G : Finset (Fin n)) (i : Fin n) (W A X Y : Values n) (o a b : ℝ) :
    exchange G (fun j => a*X j + b*Y j) i W A o =
      a*exchange G X i W A o + b*exchange G Y i W A o := by
  simp only [exchange,response_lin]
  ring

abbrev Distances (n : ℕ) := Fin n → Fin n → ℝ

def rawT (d : Distances n) (ω : Values n) (width : ℝ) (i : Fin n) : Values n :=
  fun j => exp (-width * (log (ω j/ω i))^2)/(d i j + 1/10^8)

def rawU (d : Distances n) (i : Fin n) : Values n := fun j => 1/(d i j + 1/10^8)

def filtered (ω u : Values n) (i : Fin n) : Values n :=
  fun j => u j * exp (-5 * (ω j-ω i)^2)

def towerGuard (s : ℝ) (active old : ℝ) := if threshold ≤ s then active else old
def universeGuard (s : ℝ) (active old : ℝ) := if threshold < s then active else old

theorem guard_boundary (active old : ℝ) :
    towerGuard threshold active old = active ∧ universeGuard threshold active old = old := by
  simp [towerGuard,universeGuard]

/-- Tower II uses a log-ratio preference before normalizing and adds every match after the sine. -/
def towerB (N : Graph n) (d : Distances n) (ω : Values n) (f : Values m)
    (p : ℕ) (width η : ℝ) (R : Values n) : Values n := fun i =>
  let u := rawT d ω width i
  let A := fun j => η * targets f (ω i) (ω j)
  towerGuard (∑ j ∈ N i, u j)
    (exchange (N i) R i (normalize (N i) u) A (sine p (ω i))) (R i)

/-- Universe uses the linear frequency difference after an initial normalization.
In single-frequency mode no second guard or carrier is applied. -/
def universeB (N : Graph n) (d : Distances n) (ω : Values n) (p : ℕ)
    (multi : Bool) (R : Values n) : Values n := fun i =>
  let u := normalize (N i) (rawU d i)
  let v := filtered ω u i
  if (N i).Nonempty then
    if multi then universeGuard (∑ j ∈ N i, v j)
      (exchange (N i) R i (normalize (N i) v) 0 (sine p (ω i))) (R i)
    else exchange (N i) R i u 0 1
  else R i

theorem tower_linear (N : Graph n) (d : Distances n) (ω : Values n) (f : Values m)
    (p : ℕ) (width η : ℝ) (X Y : Values n) (a b : ℝ) (i : Fin n) :
    towerB N d ω f p width η (fun j => a*X j+b*Y j) i =
    a*towerB N d ω f p width η X i + b*towerB N d ω f p width η Y i := by
  simp only [towerB,towerGuard,exchange_lin]
  split <;> rfl

theorem universe_linear (N : Graph n) (d : Distances n) (ω : Values n) (p : ℕ)
    (multi : Bool) (X Y : Values n) (a b : ℝ) (i : Fin n) :
    universeB N d ω p multi (fun j => a*X j+b*Y j) i =
    a*universeB N d ω p multi X i + b*universeB N d ω p multi Y i := by
  simp only [universeB,universeGuard,exchange_lin]
  split_ifs <;> rfl

theorem skipped (N : Graph n) (d : Distances n) (ω : Values n) (f : Values m)
    (p : ℕ) (width η : ℝ) (multi : Bool) (R : Values n) (i : Fin n) (h : N i = ∅) :
    towerB N d ω f p width η R i = R i ∧ universeB N d ω p multi R i = R i := by
  norm_num [towerB,towerGuard,threshold,universeB,h]

def post (B : Values n) (p : ℕ) : Values n := fun i => B i * prescribed p
def towerBound (R : Values n) (ε : ℝ) := 9*(1+ε * ((∑ j, |R j|)/(n:ℝ)))
def universeBound (p : ℕ) (enabled : Bool) :=
  if enabled then 9*(1+0.3*sin (2*π*0.244*p)*exp (-0.01*p)) else 9
def compress (L q : ℝ) :=
  (if q = 0 then 0 else if 0 < q then 1 else -1) *
    exp (max (-L) (min L (log (|q| + 1/10^9))))

structure Record (n : ℕ) where
  x : Values n
  r : Values n
  v : Values n

def finish (X Q Z noise : Values n) (L : ℝ) : Record n :=
  ⟨Z + noise,compress L ∘ Q,Z + noise - X⟩

def group (labels : Fin n → ℕ) (i : Fin n) :=
  Finset.univ.filter fun j => labels j = labels i

theorem separate (labels : Fin n → ℕ) (i j : Fin n) (h : labels i ≠ labels j) :
    Disjoint (group labels i) (group labels j) := by
  rw [Finset.disjoint_left]
  intro k hi hj
  exact h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

def towerRecord (N : Graph n) (labels : Fin n → ℕ) (p : ℕ) (ε : ℝ)
    (X R B noise : Values n) :=
  let Y := moved N X
  let Q := post B p
  finish X Q (fun i => band (group labels i) Q Y i) noise (towerBound R ε)

def globalFusion (Q Y : Values n) : Values n := fun i =>
  shift (0.03*Q i) (center Finset.univ Q Y) (Y i)

def universeRecord (N : Graph n) (p : ℕ) (finite enabled : Bool)
    (X B noise : Values n) :=
  let Y := moved N X
  let Q := post B p
  finish X Q (if finite then ordered N Q Y else globalFusion Q Y) noise
    (universeBound p enabled)

theorem tower_stage (N : Graph n) (labels : Fin n → ℕ) (p : ℕ) (ε : ℝ)
    (X R B noise : Values n) (i : Fin n) (h : 2 ≤ (group labels i).card) :
    let Y := moved N X
    let Q := post B p
    (towerRecord N labels p ε X R B noise).x i - noise i - Y i =
      0.02*Q i * (center (group labels i) Q Y-Y i) := by
  have hi : i ∈ group labels i := by simp [group]
  simp only [towerRecord,finish,Pi.add_apply,band,ite_eq_left (And.intro hi h),shift]
  ring

theorem universe_stage (N : Graph n) (p : ℕ) (enabled : Bool)
    (X B noise : Values n) (i : Fin n) :
    let Y := moved N X
    let Q := post B p
    (universeRecord N p true enabled X B noise).x i - noise i - row N Q Y i =
      (0.03*Q i) * center (N i) Q (fun j => if j < i then ordered N Q Y j - Y j else 0) := by
  simp only [universeRecord,finish,ite_true,Pi.add_apply,add_sub_cancel_right,correction]

end TriOctagon.Fusion
