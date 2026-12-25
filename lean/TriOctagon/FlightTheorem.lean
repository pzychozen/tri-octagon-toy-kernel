module

public import TriOctagon.FlightRun
public import TriOctagon.FlightStep
public import TriOctagon.CriticalCapture

/-! The full normalized Fourier trajectory. The real input has no external
enclosure premise, and all integer trace checks are reduced in the kernel. -/
@[expose] public section
namespace TriOctagon.Flight
open Alternating CriticalCapture

theorem fourier : Covers start Magnetic.input := by
  have h₂ : (2:ZMod 3) ≠ 0 := by decide
  have h₃ : (2:ZMod 3) ≠ 1 := by decide
  have h : In (over (int (-1)) 2) (-1/2) := by
    simpa using (exactInt (-1)).div (show (0:ℤ) < 2 by decide)
  have h₀ : In (int 0) 0 := by simpa using exactInt 0
  have h₁ : In (int 1) 1 := by simpa using exactInt 1
  have hr : In (over (root (int 3)) 2) (Real.sqrt 3/2) := by
    simpa only [Int.cast_ofNat] using (radical (exactInt 3) (by decide +kernel)).div
      (show (0:ℤ) < 2 by decide)
  simp only [Covers,Contains,Magnetic.input,start,h₂,h₃,one_ne_zero,ite_false,ite_true,
    Complex.one_re,Complex.one_im]
  exact ⟨⟨h₁,h₀⟩,⟨h,by simpa [neg_div] using h₀.sub hr⟩,h,hr⟩

variable {x : Tri} {a : Row} {u : BranchChart.U} {m μ : ℝ}

theorem prestage (h : Covers a x) :
    Covers (pre a) (Native.pre (1/20) (1/5) (paper u m μ).k x) := by
  have h₂ : (2:ZMod 3) ≠ 0 := by decide
  have h₃ : (2:ZMod 3) ≠ 1 := by decide
  have k : In k0 1 := by simpa [k0] using exactInt 1
  have l : In k1 (12208964704604097/10000000000000000) := by
    simpa only [k1,Int.cast_ofNat] using (exactInt 12208964704604097).div
      (show (0:ℤ) < 10000000000000000 by decide)
  have t : In k2 (635310346037241/100000000000000) := by
    simpa only [k2,Int.cast_ofNat] using (exactInt 635310346037241).div
      (show (0:ℤ) < 100000000000000 by decide)
  simp only [Covers,Native.pre,Native.lap,paper,h₂,h₃,one_ne_zero,ite_false,ite_true,
    show (0:ZMod 3)-1 = 2 by decide,show (1:ZMod 3)+1 = 2 by decide,
    show (2:ZMod 3)-1 = 1 by decide, show (2:ZMod 3)+1 = 0 by decide, sub_self, zero_add]
  have e := h.1.pre h.2.2 h.2.1 k
  have f := h.2.1.pre h.1 h.2.2 l
  have g := h.2.2.pre h.2.1 h.1 t
  push_cast at e f g ⊢
  exact ⟨e,f,g⟩

theorem one (h : Covers a x) (hl : In lambda (paper u m μ).l) (e : Accept a) :
    Covers (update a) (F (paper u m μ) x) := by
  have g := prestage (u:=u) (m:=m) (μ:=μ) h
  simp only [Covers,F,Native.step,Native.sync,Native.kick,
    show (0:ZMod 3)-1 = 2 by decide,show (1:ZMod 3)+1 = 2 by decide,
    show (2:ZMod 3)-1 = 1 by decide,show (2:ZMod 3)+1 = 0 by decide, sub_self, zero_add]
  exact ⟨g.1.output g.2.2 g.2.1 hl e.1,g.2.1.output g.1 g.2.2 hl e.2.1,
    g.2.2.output g.2.1 g.1 hl e.2.2⟩

theorem nested {p q : Box} {v : ℝ} (h : In p v) (e : subset p q = true) : In q v := by
  simp only [subset,decide_eq_true_eq] at e
  exact ⟨le_trans (by exact_mod_cast e.1 : (q.lo:ℝ) ≤ p.lo) h.1,
    le_trans h.2 (by exact_mod_cast e.2 : (p.hi:ℝ) ≤ q.hi)⟩

theorem include_cell {p q : C} {z : ℂ} (h : Contains p z) (e : inside p q = true) :
    Contains q z := by
  rw [inside,Bool.and_eq_true] at e
  exact ⟨nested h.1 e.1,nested h.2 e.2⟩

theorem propagation (hl : In lambda (paper u m μ).l) (n : ℕ) (h : Covers a x)
    (e : run n a = true) : Covers finish ((F (paper u m μ))^[n] x) := by
  induction n generalizing a x with
  | zero =>
    simp only [run,finalCheck,Bool.and_eq_true] at e
    exact ⟨include_cell h.1 e.1.1,include_cell h.2.1 e.1.2,include_cell h.2.2 e.2⟩
  | succ n ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Function.iterate_succ_apply]
    exact ih (one h hl e.1) e.2

theorem at_300 (u : BranchChart.U) (hl : In lambda (model u).l) :
    Covers finish (at300 (model u)) :=
  propagation (u:=u) (m:=FlipArithmetic.val u FlipJet.m₁) (μ:=1/200) hl 300 fourier checked

/-- Paper G, M3. No free trajectory, seed, radius or limit assumptions. -/
theorem entrance :
    ∃! u : BranchChart.U, FlipArithmetic.Host u ∧ FlipJet.Mu u u = u ∧ Conclusion (model u) :=
  from_flight at_300

end TriOctagon.Flight
