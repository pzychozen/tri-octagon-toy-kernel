module

public import TriOctagon.ABCTransport

/-! Enclose each stage of the straight-line evaluation. Each rule compares
a jet evaluated once on a whole box with a real function near any input. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet Boxes FlipArithmetic Eval

variable {z : V} {p : Params Jet} {q : Params ℝ}
variable {t n : Jet} {f g : V → ℝ}
variable {w : Vec Jet} {W : V → Vec ℝ}
variable {r h ρ k : Pair Jet} {R H P K : V → Pair ℝ}
def Twins (z : V) (r : Pair Jet) (R : V → Pair ℝ) :=
  ∀ i, Twin z (r i) (fun j => R j i)

theorem enc_b (c : Params.Rel (Constant z) p q) (e : Enc z n g) :
    Twins z (b p n) (fun j => b q (g j)) :=
  fun i => ⟨c.ve i,e.mul (c.vp i)⟩

theorem enc_pr (c : Params.Rel (Constant z) p q) (a : Enc z t f)
    (e : ∀ i, Enc z (w i) (fun j => W j i)) (d : Twins z r R) :
    Twins z (pr p t w r) (fun j => pr q (f j) (W j) (R j)) := by
  intro i
  have x := e i
  have l := (d i).full a
  have u : Enc z (p.u i) (fun _ => q.u i) := c.u i
  have ep : Enc z p.ep (fun _ => q.ep) := c.ep
  have m := dot (r := p.JR i) (R := fun _ => q.JR i) (S := W) (fun j => c.JR i j) e
  have three := ((one z).add (one z)).add (one z)
  exact ⟨u,m.sub (ep.mul ((((((three.mul u).mul a).mul (x.mul x)).add
    (u.mul (l.mul l))).add ((a.mul a).mul ((x.mul x).mul x))).add ((a.mul x).mul (l.mul l))))⟩

theorem enc_pi (c : Params.Rel (Constant z) p q) (a : Enc z t f)
    (e : ∀ i, Enc z (w i) (fun j => W j i)) (d : Twins z r R) :
    Twins z (pi p t w r) (fun j => pi q (f j) (W j) (R j)) := by
  intro i
  have x := e i
  have y := d i
  have m := (((d 0).scale (c.M i 0)).plus ((d 1).scale (c.M i 1))).plus ((d 2).scale (c.M i 2))
  have l := (((unitT z).scale (((one z).add (one z)).mul (c.u i))).scale x).mul a y
  have j := (((unitT z).mul a (unitT z)).scale (x.mul x)).mul a y
  exact m.sub (((l.plus j).plus ((unitT z).mul a (y.cube a))).scale c.ep)

theorem enc_radii (a : Enc z t f) (l : Twins z r R) (m : Twins z h H) :
    Twins z (radii Jet.sqrt t r h) (fun j => radii Real.sqrt (f j) (R j) (H j)) :=
  fun i => (((l i).mul a (l i)).plus ((unitT z).mul a ((m i).mul a (m i)))).root a

theorem enc_term (a : Enc z t f) (l : Twins z r R) (m : Twins z h H)
    (u : Twins z ρ P) (i j : Site) :
    Twin z (term t r h ρ i j) (fun v => term (f v) (R v) (H v) (P v) i j) := by
  have b := ((l j).mul a (l i)).plus (((unitT z).mul a (m j)).mul a (m i))
  have d := ((m j).mul a (l i)).sub ((l j).mul a (m i))
  have three := ((one z).add (one z)).add (one z)
  exact ((((b.mul a b).scale three).mul a d).sub ((unitT z).mul a (d.cube a))).div a
    (((u j).cube a).mul a ((u i).cube a))

theorem enc_phase (c : Params.Rel (Constant z) p q) (a : Enc z t f)
    (e : Enc z n g) (l : Twins z r R) (m : Twins z h H) (u : Twins z ρ P) :
    Twins z (phase p t n r h ρ) (fun j => phase q (f j) (g j) (R j) (H j) (P j)) := by
  have s : Twin z ⟨p.lc,n⟩ (fun j => ⟨q.lc,g j⟩) := ⟨c.lc,e⟩
  exact fun i => s.mul a ((enc_term a l m u i (i+1)).plus (enc_term a l m u i (i+2)))

theorem enc_outR (a : Enc z t f) (l : Twins z r R) (m : Twins z h H) (u : Twins z k K) :
    Twins z (outR trig t r h k) (fun j => outR tail (f j) (R j) (H j) (K j)) :=
  fun i => ((l i).mul a ((u i).trig a false)).sub
    (((unitT z).mul a (m i)).mul a ((u i).mul a ((u i).trig a true)))

theorem enc_outI (a : Enc z t f) (l : Twins z r R) (m : Twins z h H) (u : Twins z k K) :
    Twins z (outI trig t r h k) (fun j => outI tail (f j) (R j) (H j) (K j)) :=
  fun i => ((l i).mul a ((u i).mul a ((u i).trig a true))).plus
    ((m i).mul a ((u i).trig a false))

theorem enc_anchor (c : Params.Rel (Constant z) p q) (l : Twins z r R) :
    Twin z (anchor p.u r) (fun j => anchor q.u (R j)) :=
  (((l 0).scale (c.u 0)).plus ((l 1).scale (c.u 1))).plus ((l 2).scale (c.u 2))

variable {x y d : DD Jet} {X Y D : V → DD ℝ}

theorem enc_den (a : Enc z t f) (b : Twin z x X) (e : Twin z y Y) :
    Twin z (den Jet.sqrt t x y) (fun j => den Real.sqrt (f j) (X j) (Y j)) :=
  ((b.mul a b).plus ((unitT z).mul a (e.mul a e))).root a

theorem enc_qr (a : Enc z t f) (l : Twins z r R) (m : Twins z h H)
    (b : Twin z x X) (e : Twin z y Y) (v : Twin z d D) :
    Twins z (qr t r h x y d) (fun j => qr (f j) (R j) (H j) (X j) (Y j) (D j)) :=
  fun i => (((l i).mul a b).plus (((unitT z).mul a (m i)).mul a e)).div a v

theorem enc_qi (a : Enc z t f) (l : Twins z r R) (m : Twins z h H)
    (b : Twin z x X) (e : Twin z y Y) (v : Twin z d D) :
    Twins z (qi t r h x y d) (fun j => qi (f j) (R j) (H j) (X j) (Y j) (D j)) :=
  fun i => (((m i).mul a b).sub ((l i).mul a e)).div a v

theorem enc_result (c : Params.Rel (Constant z) p q)
    (e : ∀ i, Enc z (w i) (fun j => W j i)) (a : Enc z n g) (l : Twins z r R) (m : Twins z h H) :
    ∀ i, Enc z (result p w n r h i) (fun j => result q (W j) (g j) (R j) (H j) i) := by
  have v (b : Bool) := (dot (r := p.V b) (R := fun _ => q.V b) (s := fun i => (h i).d)
    (S := fun j i => (H j i).d) (fun i => c.V b i) (fun i => (m i).rest)).add (a.mul (c.perp b))
  intro i
  fin_cases i
  · exact (l 0).rest.sub (e 0)
  · exact (l 1).rest.sub (e 1)
  · exact (l 2).rest.sub (e 2)
  · exact v false
  · exact v true

end TriOctagon.ABC.Sweep
