module

public import TriOctagon.Boundary

/-!
NGI 17. A Gabriel gate compares the signed diameter-ball test with a
fixed cutoff for every other site. The transformations below act on the
whole list of blockers as well as both endpoints. Angles use their
cosine and sine, allowing exact algebra without a time parametrization.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.MirrorControl
open Boundary

def sub (a b : Point) : Point := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def add (a b : Point) : Point := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (k : ℝ) (p : Point) : Point := ⟨k*p.x,k*p.y,k*p.z⟩

def test (p q x : Point) := dot (sub p x) (sub q x)
def Allowed {ι : Type} (τ : ℝ) (p q : Point) (xs : ι → Point) :=
  ∀ i, τ < test p q (xs i)

def Rigid (F : Point → Point) := ∀ p q x, test (F p) (F q) (F x) = test p q x

theorem sphere (p q x : Point) :
    4 * test p q x =
      dot (sub (scale 2 x) (add p q)) (sub (scale 2 x) (add p q)) -
      dot (sub p q) (sub p q) := by
  simp only [test,dot,sub,scale,add]
  ring

theorem orthogonal {U : Point → Point} (d : ∀ x y, dot (U x) (U y) = dot x y)
    (b : Point) : Rigid (fun p => add (U p) b) := by
  have expand (p q x : Point) :
      test p q x = dot p q - dot p x - dot x q + dot x x := by
    simp only [test,sub,dot]; ring
  intro p q x
  calc
    _ = test (U p) (U q) (U x) := by simp only [test,dot,sub,add]; ring
    _ = test p q x := by simp only [expand,d]

theorem rigid_access {F : Point → Point} (h : Rigid F) {ι : Type}
    (τ : ℝ) (p q : Point) (xs : ι → Point) :
    Allowed τ (F p) (F q) (F ∘ xs) ↔ Allowed τ p q xs := by
  simp only [Allowed, Function.comp_apply, h _ _ _]

theorem relabel {ι κ : Type} (e : κ ≃ ι) (τ : ℝ) (p q : Point) (xs : ι → Point) :
    Allowed τ p q (xs ∘ e) ↔ Allowed τ p q xs := by
  constructor
  · intro h i
    simpa using h (e.symm i)
  · exact fun h j => h (e j)

theorem scaled (k : ℝ) (p q x : Point) :
    test (scale k p) (scale k q) (scale k x) = k^2 * test p q x := by
  simp only [test,dot,scale,sub]; ring

theorem rescaled_cutoff {k : ℝ} (hk : k ≠ 0) {ι : Type} (τ : ℝ)
    (p q : Point) (xs : ι → Point) :
    Allowed (k^2*τ) (scale k p) (scale k q) (scale k ∘ xs) ↔ Allowed τ p q xs := by
  have pos : 0 < k^2 := by positivity
  simp only [Allowed,Function.comp_apply,scaled,mul_lt_mul_iff_right₀ pos]

def waist (p : Point) : Point := ⟨p.x,p.y,-p.z⟩
def roll (p : Point) : Point := ⟨-p.x,p.y,-p.z⟩
def spin (c s : ℝ) (p : Point) : Point := ⟨c*p.x-s*p.y,s*p.x+c*p.y,p.z⟩

theorem waist_rigid : Rigid waist := by
  intro p q x
  simp only [test,dot,sub,waist]; ring

theorem roll_rigid : Rigid roll := by
  intro p q x
  simp only [test,dot,sub,roll]; ring

theorem spin_rigid {c s : ℝ} (h : c^2+s^2 = 1) : Rigid (spin c s) := by
  intro p q x
  simp only [test,dot,sub,spin]
  linear_combination ((p.x-x.x)*(q.x-x.x)+(p.y-x.y)*(q.y-x.y)) * h

theorem commute (c s : ℝ) (p : Point) : waist (spin c s p) = spin c s (waist p) := rfl

theorem conjugate (c s : ℝ) (p : Point) : roll (spin c s p) = spin c (-s) (roll p) := by
  unfold spin roll
  congr 1 <;> ring

/-- The center site can be taken as a fixed point at the origin. -/
structure Site where
  point : Point
  moving : Bool

def atPose (c s b : ℝ) (v : Site) : Point :=
  if v.moving then scale b (spin c s v.point) else v.point

def carry (F : Point → Point) (v : Site) : Site := ⟨F v.point,v.moving⟩

def eligible {ι : Type} (τ c s b : ℝ) (p q : Site) (xs : ι → Site) :=
  Allowed τ (atPose c s b p) (atPose c s b q) (atPose c s b ∘ xs)

theorem waist_pose (c s b : ℝ) (v : Site) :
    atPose c s b (carry waist v) = waist (atPose c s b v) := by
  obtain ⟨v, h⟩ := v
  cases h
  · rfl
  · simp [atPose, carry]
    unfold waist spin scale
    congr 1
    ring

theorem roll_pose (c s b : ℝ) (v : Site) :
    atPose c s b (carry roll v) = roll (atPose c (-s) b v) := by
  obtain ⟨v, h⟩ := v
  cases h
  · rfl
  · simp [atPose, carry]
    unfold roll spin scale
    congr 1 <;> ring

theorem duplicate {ι : Type} (τ c s b : ℝ) (p q : Site) (xs : ι → Site) :
    eligible τ c s b (carry waist p) (carry waist q) (carry waist ∘ xs) ↔
      eligible τ c s b p q xs := by
  simp only [eligible, Allowed, Function.comp_apply,waist_pose,waist_rigid _ _ _]

theorem reversed {ι : Type} (τ c s b : ℝ) (p q : Site) (xs : ι → Site) :
    eligible τ c s b (carry roll p) (carry roll q) (carry roll ∘ xs) ↔
      eligible τ c (-s) b p q xs := by
  simp only [eligible, Allowed, Function.comp_apply,roll_pose,roll_rigid _ _ _]

end TriOctagon.MirrorControl
