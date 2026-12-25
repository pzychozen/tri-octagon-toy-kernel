module

public import TriOctagon.TubeJoin
public import TriOctagon.ReturnData

/-! The same two regions and dyadic centre as CA04, with an independent
and deliberately looser certificate for the actual map. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes ReturnBox ReturnData
open StripJet (Jet)
open scoped NNReal
noncomputable section

def block := path 800 0
def cycle := future 800 0
def defect : Plane := (1/10^9,1/10^9)
def topRow : Plane := (1/10^9,1/10^9)
def lowRow : Plane := (8/1000,95/100)
def ratio : ℝ≥0 := 96/100

theorem scales : Checks large defect topRow lowRow ratio ∧ Checks small defect topRow lowRow ratio := by
  constructor <;> constructor <;> norm_num [large,small,defect,topRow,lowRow,ratio]

theorem contain {x : Plane} (h : x ∈ region centre large) :
    In wideC x.1 ∧ In wideV x.2 := by
  have hc := abs_le.mp h.1
  have hv := abs_le.mp h.2
  norm_num [centre,large] at hc hv
  norm_num [In,wideC,wideV,span,Boxes.S]
  constructor <;> constructor <;> linarith

theorem origin : In baseC centre.1 ∧ In baseV centre.2 := by
  norm_num [centre,In,baseC,baseV,span,Boxes.S]

theorem enclose_input {m n : ℕ} {c v e f : Box} {x : Plane}
    (h : Pass false (encloses e f) m n (seed c v)) (hc : In c x.1) (hv : In v x.2) :
    safe m n x ∧ In e (path m n x).1 ∧ In f (path m n x).2 := by
  obtain ⟨hs,b,hb,ha,hv'⟩ :=
    value_pass h (x:=x) ⟨rfl,rfl⟩ ⟨first hc,second hv⟩
  rw [encloses,Bool.and_eq_true] at hb
  exact ⟨hs,subset_box hb.1 ha,subset_box hb.2 hv'⟩

theorem centre_output (h : Pass false near 800 0 (seed baseC baseV)) :
    |(block centre).1-centre.1| ≤ defect.1 ∧ |(block centre).2-centre.2| ≤ defect.2 := by
  obtain ⟨_,hp,hq⟩ := enclose_input h origin.1 origin.2
  generalize he : path 800 0 centre = x at hp hq
  unfold block
  rw [he]
  norm_num [In,span,Boxes.S] at hp hq
  norm_num [abs_le,centre,defect]
  constructor <;> constructor <;> linarith only [hp,hq]

theorem entered {x : Plane} (h : Pass false arrivals 799 1 (seed launchC launchV))
    (hc : In launchC x.1) (hv : In launchV x.2) :
    safe 799 1 x ∧ path 799 1 x ∈ region centre large := by
  obtain ⟨hs,hp,hq⟩ := enclose_input h hc hv
  refine ⟨hs,?_⟩
  generalize path 799 1 x = y at hp hq ⊢
  norm_num [In,span,Boxes.S] at hp hq
  norm_num [region,abs_le,centre,large]
  constructor <;> constructor <;> linarith only [hp,hq]

theorem symmetric_bound {b : Box} {v : ℝ} {m : ℤ}
    (h : within b (band m) = true) (hx : In b v) : |v| ≤ m / (Boxes.S:ℝ) := by
  obtain ⟨hl,hr⟩ := subset_box h hx
  rw [abs_le,← neg_div]
  simp only [band,Int.cast_neg] at hl hr
  exact ⟨(div_le_iff₀ positive).mpr hl,(le_div_iff₀ positive).mpr hr⟩

def RowAt (f : Plane → ℝ) (x m : Plane) :=
  HasFDerivAt f (fderiv ℝ f x) x ∧
  ∀ v, |fderiv ℝ f x v| ≤ m.1 * |v.1| + m.2 * |v.2|

theorem bounded {x : Plane} {u : Jet} {f : Plane → ℝ} {a b : ℤ} {m : Plane}
    (h : Tracks x u f) (ho : u.ok = true)
    (ha : within (u.d 0) (band a) = true) (hb : within (u.d 1) (band b) = true)
    (ea : (a:ℝ)/Boxes.S = m.1) (eb : (b:ℝ)/Boxes.S = m.2) : RowAt f x m := by
  obtain ⟨_,hd,hr⟩ := h ho
  refine ⟨hd.hasFDerivAt,fun v => (linear _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))⟩
  · exact (symmetric_bound ha (hr false)).trans_eq ea
  · exact (symmetric_bound hb (hr true)).trans_eq eb

theorem rows (h : Pass true slope 800 0 (seed wideC wideV))
    {x : Plane} (hx : x ∈ region centre large) :
    safe 800 0 x ∧ RowAt (fun y => (block y).1) x topRow ∧
      RowAt (fun y => (block y).2) x lowRow := by
  obtain ⟨ha,hb⟩ := contain hx
  obtain ⟨hs,z,hz,ho,ht⟩ := through (x:=x) (f:=id) h ⟨rfl,rfl⟩ ⟨first ha,second hb⟩
  simp only [slope,Bool.and_eq_true] at hz
  refine ⟨hs,bounded ht.1 ho.1 hz.1.1.1 hz.1.1.2 ?_ ?_,bounded ht.2 ho.2 hz.1.2 hz.2 ?_ ?_⟩ <;>
    norm_num [Boxes.S,topRow,lowRow]

end
end TriOctagon.Tube
