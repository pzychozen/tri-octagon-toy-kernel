import CycleChord

/-! No ties in the discrete assignment between the two limiting root pairs.
No intermediate samples are used for this test. -/
noncomputable section
namespace TriOctagon.CycleCost
open CycleChord Readouts
open Strip (V reflect)
open StripGraph (input stage fr fi xr xi full Site)
open StripNewton (Parameters domain)
open Alternating (Model F quotient)
open VesicaOrigins (delta delta_sides plus minus offset spread_square)

def gap (x : Triad) (i j : Site) :=
  ((x i).im - (x j).im)^2 - ((x i).re - (x j).re)^2

theorem identity (x : Triad) :
    9*(delta x).re = gap x 0 1 + gap x 0 2 + gap x 1 2 := by
  rw [delta_sides]
  norm_num [gap,div_eq_mul_inv,sq]
  ring

def cell (a b : Site → Boxes.Box) (i j : Site) :=
  Boxes.minus (Boxes.sq (Boxes.minus (b i) (b j))) (Boxes.sq (Boxes.minus (a i) (a j)))

def sum (a b : Site → Boxes.Box) :=
  Boxes.plus (Boxes.plus (cell a b 0 1) (cell a b 0 2)) (cell a b 1 2)

theorem positive {x : Triad} {a b : Site → Boxes.Box}
    (r : ∀ i, Boxes.In (a i) (x i).re) (s : ∀ i, Boxes.In (b i) (x i).im)
    (ok : 0 < (sum a b).lo) : 0 < (delta x).re := by
  have bound (i j : Site) : Boxes.In (cell a b i j) (gap x i j) :=
    ((s i).sub (s j)).pow2.sub ((r i).sub (r j)).pow2
  have hp := StripJet.positive_of (((bound 0 1).add (bound 0 2)).add (bound 1 2)) ok
  rw [← identity] at hp
  linarith

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {p : Model} {z : V}

theorem endpoints (hp : Parameters p) (hz : z ∈ domain) :
    0 < (delta (input p z)).re ∧ 0 < (delta (F p (input p z))).re := by
  have h := hp.fullInput hz
  constructor
  · exact positive (a:=fun i => (xr full i).v) (b:=fun i => (xi full i).v)
      (fun i => (h.real i (by rfl)).1) (fun i => (h.imag i (by rfl)).1) (by decide +kernel)
  · exact positive (a:=fun i => (fr full i).v) (b:=fun i => (fi full i).v)
      (fun i => (h.turn_re i ((by decide +kernel : ∀ j : Site, (fr full j).ok = true) i)).1)
      (fun i => (h.turn_im i ((by decide +kernel : ∀ j : Site, (fi full j).ok = true) i)).1)
      (by decide +kernel)

theorem mirrored (x : Triad) : (delta (mirror x)).re = (delta x).re := by
  have hg (i j : Site) : gap (mirror x) i j = gap x i j := by
    simp only [gap,mirror,Complex.conj_im,Complex.conj_re]
    ring
  have h := identity (mirror x)
  rw [hg,hg,hg,← identity] at h
  linarith

theorem cost_difference (x y : Triad) :
    cost (plus x) (minus x) (plus y) (minus y) -
    cost (plus x) (minus x) (minus y) (plus y) =
      -8*((offset x).re*(offset y).re + (offset x).im*(offset y).im) := by
  simp only [cost,plus,minus,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

theorem cone {x : Triad} (h : 0 < (delta x).re) :
    (offset x).im^2 < (offset x).re^2 := by
  rw [← spread_square,sq,Complex.mul_re] at h
  nlinarith

theorem no_tie {x y : Triad} (hx : 0 < (delta x).re) (hy : 0 < (delta y).re) :
    cost (plus x) (minus x) (plus y) (minus y) ≠
    cost (plus x) (minus x) (minus y) (plus y) := by
  intro e
  have h := cost_difference x y
  rw [e,sub_self] at h
  have h₀ : (offset x).re*(offset y).re = -((offset x).im*(offset y).im) := by linarith
  have lt := (mul_le_mul_of_nonneg_right (cone hx).le (sq_nonneg (offset y).im)).trans_lt
    (mul_lt_mul_of_pos_left (cone hy) ((sq_nonneg _).trans_lt (cone hx)))
  rw [← mul_pow,← mul_pow,h₀,neg_sq] at lt
  exact lt.ne rfl

theorem cost_rotated {b : ℂ} (hb : ‖b‖ = 1) (a c d e : ℂ) :
    cost (b*a) (b*c) (b*d) (b*e) = cost a c d e := by
  simp only [cost,← mul_sub,norm_mul,hb,one_mul]

def Strict (x y : Triad) : Prop :=
  ∀ b : ℂ, ‖b‖ = 1 →
    cost (b*plus x) (b*minus x) (b*plus y) (b*minus y) ≠
    cost (b*plus x) (b*minus x) (b*minus y) (b*plus y)

theorem selected (hp : Parameters p) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) :
    Strict (input p z) (F p (input p z)) ∧ Strict (input p z) (quotient p (input p z)) := by
  obtain ⟨hx,hy⟩ := endpoints hp hz
  constructor
  · intro b hb
    rw [cost_rotated hb,cost_rotated hb]
    exact no_tie hx hy
  · intro b hb
    rw [cost_rotated hb,cost_rotated hb,(StripCase.cycle hp hz he).eqn]
    exact no_tie hx (by rw [mirrored]; exact hx)

#print axioms selected
end TriOctagon.CycleCost
