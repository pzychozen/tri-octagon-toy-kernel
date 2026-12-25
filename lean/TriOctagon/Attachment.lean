module

public import TriOctagon.Transport
public import TriOctagon.Readouts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Matched tangent coordinates and the native step

Paper B §§3–6 and Atlas 04. These are free vectors at labelled faces.
The real-linear correspondence uses the same zero-relative-phase matching
as the shell transport. No additional forcing or feedback is present.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Attachment

open Shell Readouts
open scoped ComplexConjugate

abbrev Ambient := ZMod 3 → Point
def label (i : ZMod 3) : Panel := i

def embed (z : Triad) : Ambient := fun i => decode (label i) (z i)
def read (x : Ambient) : Triad := fun i => encode (label i) (x i)

theorem decode_add (i : Panel) (z w : ℂ) :
    decode i (z + w) = decode i z + decode i w := by
  simp [decode, add_mul]

theorem decode_sub (i : Panel) (z w : ℂ) :
    decode i (z - w) = decode i z - decode i w := by
  simp [decode, sub_mul]

theorem decode_scale (i : Panel) (r : ℝ) (z : ℂ) : decode i (r • z) = r • decode i z := by
  simp [decode, mul_assoc]

theorem quarter_turn (i : Panel) (z : ℂ) :
    cross (normal i) (decode i z) = decode i (Complex.I * z) := by
  simp [decode, tangent, cross, ez, normal_horizontal]
  exact ⟨by ring, by ring, by linear_combination z.re * normal_unit i⟩

theorem quarter_twice (i : Panel) (x : Point) (ht : dot x (normal i) = 0) :
    cross (normal i) (cross (normal i) x) = -x := by
  rw [← (decode_encode_iff i x).mpr ht, quarter_turn, quarter_turn,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  simp [decode]

theorem area_compatible (i : Panel) (z w : ℂ) :
    dot (cross (normal i) (decode i z)) (decode i w) = Readouts.area z w := by
  rw [quarter_turn, decode_dot]
  simp [Readouts.area]
  ring

theorem transport_commutes (i j : Panel) (x : Point) (ht : dot x (normal j) = 0) :
    transport i j (cross (normal j) x) = cross (normal i) (transport i j x) := by
  rw [← (decode_encode_iff j x).mpr ht, quarter_turn, transport_decode,
    transport_decode, quarter_turn]

theorem transport_inner (i j : Panel) (x y : Point)
    (hx : dot x (normal j) = 0) (hy : dot y (normal j) = 0) :
    dot (transport i j x) (transport i j y) = dot x y := by
  rw [← (decode_encode_iff j x).mpr hx, ← (decode_encode_iff j y).mpr hy,
    transport_decode, transport_decode, decode_dot, decode_dot]

theorem transport_onto (i j : Panel) (y : Point) (hy : dot y (normal i) = 0) :
    ∃ x, dot x (normal j) = 0 ∧ transport i j x = y :=
  ⟨decode j (encode i y), tangent_decode _ _, by
    rw [transport_decode, (decode_encode_iff i y).mpr hy]⟩

def tangentSpace : Submodule ℝ Ambient where
  carrier := {x | ∀ i, dot (x i) (normal (label i)) = 0}
  zero_mem' := by intro i; simp [dot]
  add_mem' := by
    intro x y hx hy i
    have he : ∀ i, dot (x i) (normal (label i)) = 0 := hx
    have hf : ∀ i, dot (y i) (normal (label i)) = 0 := hy
    specialize he i
    specialize hf i
    simp only [dot, Pi.add_apply, Prod.fst_add, Prod.snd_add] at *
    linarith only [he, hf]
  smul_mem' := by
    intro r x hx i
    have he : ∀ i, dot (x i) (normal (label i)) = 0 := hx
    specialize he i
    simp [dot] at he ⊢
    linear_combination r * he

theorem read_embed (z : Triad) : read (embed z) = z := by
  funext i
  exact encode_decode _ _

theorem embed_read (x : Ambient) : embed (read x) = x ↔ x ∈ tangentSpace := by
  constructor
  · intro h i
    exact (decode_encode_iff i _).mp (congrFun h i)
  · intro h
    exact funext fun i => (decode_encode_iff i _).mpr (h i)

/-- The ambient storage has three normal constraints. -/
def coordinates : Triad ≃ₗ[ℝ] tangentSpace where
  toFun z := ⟨embed z, fun i => tangent_decode i _⟩
  invFun x := read x.val
  left_inv := read_embed
  right_inv := fun x => Subtype.ext ((embed_read x.val).mpr x.property)
  map_add' z w := Subtype.ext (funext fun i => decode_add i (z i) (w i))
  map_smul' r z := Subtype.ext (funext fun i => decode_scale i r (z i))

theorem dimensions :
    Module.finrank ℝ Ambient = 9 ∧ Module.finrank ℝ tangentSpace = 6 := by
  rw [← coordinates.finrank_eq]
  simp [Ambient, Point, Triad, Module.finrank_pi_fintype, ZMod.card]

theorem inner_sum (z w : Triad) :
    ∑ i, dot (embed z i) (embed w i) = ∑ i, (conj (z i) * w i).re := by
  apply Finset.sum_congr rfl
  intro i _
  exact (decode_dot i (z i) (w i)).trans (by simp [Complex.mul_re])

/-! ## Coordinate conjugacy, including zero prestage entries -/

/-- The two transported differences are evaluated in the destination plane. -/
def facePre (eps g : ℝ) (k : Native.Wells 3) (x : Ambient) : Ambient := fun i =>
  x i + (eps * (k i - dot (x i) (x i))) • x i +
    g • ((transport (label i) (label (i-1)) (x (i-1)) - x i) +
         (transport (label i) (label (i+1)) (x (i+1)) - x i))

def faceTurn (i : Panel) (v : Point) (d : ℝ) :=
  Real.cos d • v + Real.sin d • cross (normal i) v

def faceStep (eps g l : ℝ) (k : Native.Wells 3) (x : Ambient) : Ambient :=
  let v := facePre eps g k x
  fun i => faceTurn (label i) (v i) (Native.kick l (read v) i)

theorem turn_identity (i : Panel) (z : ℂ) (d : ℝ) :
    faceTurn i (decode i z) d = decode i (Native.turn z d) := by
  rw [faceTurn, quarter_turn, ← decode_scale, ← decode_scale, ← decode_add]
  apply congrArg (decode i)
  apply Complex.ext <;>
    simp only [Native.turn, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

theorem pre_identity (eps g : ℝ) (k : Native.Wells 3) (z : Triad) :
    facePre eps g k (embed z) = embed (Native.pre eps g k z) := by
  funext i
  simp only [facePre, embed]
  rw [transport_decode, transport_decode, ← decode_sub, ← decode_sub, ← decode_add,
    ← decode_scale, ← decode_scale, ← decode_add, ← decode_add]
  apply congrArg (decode (label i))
  rw [dot_identity, Native.pre, Native.lap, ← Complex.ofReal_pow, Complex.sq_norm,
    Complex.real_smul, Complex.real_smul]
  push_cast
  ring
where
  dot_identity (i : Panel) (z : ℂ) : dot (decode i z) (decode i z) = Complex.normSq z := by
    rw [decode_dot, Complex.normSq_apply]

theorem step_identity (eps g l : ℝ) (k : Native.Wells 3) (z : Triad) :
    faceStep eps g l k (embed z) = embed (Native.step eps g l k z) := by
  funext i
  simp only [faceStep, pre_identity, read_embed]
  exact turn_identity i _ _

theorem conjugacy (eps g l : ℝ) (k : Native.Wells 3) (x : Ambient) (ht : x ∈ tangentSpace) :
    faceStep eps g l k x = embed (Native.step eps g l k (read x)) := by
  rw [← step_identity, (embed_read x).mpr ht]

theorem iterates (eps g l : ℝ) (k : Native.Wells 3) (z : Triad) (n : ℕ) :
    (faceStep eps g l k)^[n] (embed z) = embed ((Native.step eps g l k)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_identity]

end TriOctagon.Attachment
