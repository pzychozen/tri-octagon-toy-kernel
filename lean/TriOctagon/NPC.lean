module

public import TriOctagon.Arc
public import TriOctagon.ZeroStratum

/-!
# Native potential and closed coherence

The exact five-coordinate image comes from Bearings. This file derives both
the matrix update and all energy readouts on that image, using the actual
native parameters and the matched shell transport.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Coherence Symmetry
open scoped ComplexConjugate

abbrev Site := ZMod 3
abbrev Mat := Site → Site → ℝ
def realGram (x : Tri) : Mat := fun i j => (raw x i j).re
def intensities (x : Tri) : Wells 3 := fun i => ‖x i‖^2

/-- d = 1 gives M, d = 0 gives N = M - I. -/
def row (d : ℝ) (s : Wells 3) (i j : Site) : ℝ :=
  if j = i then d - 1/30 + (phaseWells i - s i)/10 else 1/60
def act (d : ℝ) (x : Tri) (i : Site) :=
  ∑ j, (row d (intensities x) i j : ℂ) * x j

theorem act_eq (d : ℝ) (x : Tri) (i : Site) :
    act d x i = stage x i + ((d : ℂ)-1)*x i := by
  have h : (Finset.univ : Finset Site) = {i,i-1,i+1} := by revert i; decide
  have h₁ : i ∉ ({i-1,i+1} : Finset Site) := by revert i; decide
  have h₂ : i-1 ∉ ({i+1} : Finset Site) := by revert i; decide
  have h₃ : i-1 ≠ i := by revert i; decide
  have h₄ : i+1 ≠ i := by revert i; decide
  rw [act,h,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton,stage_eq]
  simp only [row,ite_true,h₃,h₄,ite_false,intensities,coeff]
  push_cast
  ring

def sandwich (d : ℝ) (s : Wells 3) (H : Gram 3) : Gram 3 := fun i j =>
  ∑ k, ∑ l, (row d s i k : ℂ) * (row d s j l : ℂ) * H k l

theorem sandwich_raw (d : ℝ) (x : Tri) :
    sandwich d (intensities x) (raw x) = raw (act d x) := by
  funext i j
  rw [raw,act,act,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [raw,map_mul,Complex.conj_ofReal]
  ring

def recover (y : Data) := raw (rep y)
def extract (H : Gram 3) : Data := (fun i => (H i i).re,-(H 0 1).im,-(H 0 2).im)
def advance (y : Data) := gramSync (1/300) (sandwich 1 y.1 (recover y))
def reduced (y : Data) := extract (advance y)

theorem recover_keep {x : Tri} (hx : Admitted x) : recover (keep x) = raw x := by
  rw [recover,rep_keep hx,raw_rotate x (by rw [Complex.norm_conj,anchor_unit hx])]

theorem extract_raw (x : Tri) : extract (raw x) = keep x := by
  simp only [extract,diagonal,Complex.ofReal_re,keep]
  simp [raw]
  constructor <;> ring

theorem advance_keep {x : Tri} (hx : Admitted x) : advance (keep x) = raw (phaseStep x) := by
  have he : act 1 x = stage x := by funext i; simp [act_eq]
  rw [advance,recover_keep hx]
  change gramSync _ (sandwich 1 (intensities x) (raw x)) = raw (sync _ (stage x))
  rw [sandwich_raw,he,gram_regular _ (stage_nonzero hx)]

theorem autonomous {x : Tri} (hx : Admitted x) : reduced (keep x) = keep (phaseStep x) := by
  rw [reduced,advance_keep hx,extract_raw]

theorem retained_closed {y : Data} (hy : y ∈ retained) :
    reduced y ∈ retained ∧ reduced y = Bearings.next phaseStep y := by
  have h := rep_props hy
  have he := autonomous h.1
  rw [h.2.1] at he
  exact ⟨⟨_,phase_invariant h.1,he.symm⟩,he⟩

theorem all_steps {x : Tri} (hx : Admitted x) (n : ℕ) :
    reduced^[n] (keep x) = keep (phaseStep^[n] x) ∧ Admitted (phaseStep^[n] x) ∧
    ∀ i, stage (phaseStep^[n] x) i ≠ 0 := by
  induction n with
  | zero => exact ⟨rfl,hx,stage_nonzero hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1,autonomous ih.2.1]
    exact ⟨rfl,phase_invariant ih.2.1,stage_nonzero (phase_invariant ih.2.1)⟩

def edge (x : Tri) (i j : Site) : ℝ := ‖x i - x j‖^2
def readEdge (s : Wells 3) (G : Mat) (i j : Site) := s i + s j - 2 * G i j
def energy (s : Wells 3) (E : Mat) : ℝ :=
  1/10 * (∑ i, (s i ^ 2 / 4 - phaseWells i * s i / 2)) +
    1/120 * (E 0 1 + E 0 2 + E 1 2)
def potential (x : Tri) := energy (intensities x) (edge x)
def prestageSq (x : Tri) := ∑ i, ‖stage x i - x i‖^2
def trace (s : Wells 3) (G : Mat) : ℝ :=
  ∑ i, ∑ k, ∑ l, row 0 s i k * row 0 s i l * G k l

theorem edge_formula (x : Tri) : readEdge (intensities x) (realGram x) = edge x := by
  funext i j
  simp only [readEdge,intensities,realGram,raw,edge,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem matched (x : Tri) (i j : Shell.Panel) :
    let v := Shell.decode i (x i) - Shell.transport i j (Shell.decode j (x j))
    Shell.dot v v = edge x i j := by
  have hd : Shell.decode i (x i) - Shell.decode i (x j) = Shell.decode i (x i - x j) := by
    simp [Shell.decode,sub_mul]
  dsimp only
  rw [Shell.transport_decode,hd,Shell.decode_dot]
  exact Complex.normSq_eq_norm_sq _

theorem trace_formula (x : Tri) : trace (intensities x) (realGram x) = prestageSq x := by
  have he : act 0 x = fun i => stage x i - x i := by
    funext i
    simp [act_eq,sub_eq_add_neg]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun H : Gram 3 => (H i i).re) (sandwich_raw 0 x)
  rw [he,diagonal,Complex.ofReal_re] at h
  simpa only [realGram,sandwich,Complex.re_sum,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

def S (y : Data) : Mat := fun i j => (recover y i j).re
def savedEdge (y : Data) := readEdge y.1 (S y)
def savedPotential (y : Data) := energy y.1 (savedEdge y)
def savedSq (y : Data) := trace y.1 (S y)

theorem retention {x : Tri} (hx : Admitted x) :
    savedEdge (keep x) = edge x ∧ savedPotential (keep x) = potential x ∧
    savedSq (keep x) = prestageSq x := by
  have h : S (keep x) = realGram x := by unfold S; rw [recover_keep hx]; rfl
  have he : savedEdge (keep x) = edge x := by rw [savedEdge,h]; exact edge_formula x
  rw [savedPotential,he,savedSq,h]
  exact ⟨rfl,rfl,trace_formula x⟩

end TriOctagon.NPC
