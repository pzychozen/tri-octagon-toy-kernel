module

public import TriOctagon.TubePath
public import TriOctagon.TubeCert

/-! Value-only passes may restart derivatives at each handoff. The full
pass must carry both partials of each output, in the original coordinates. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes ReturnBox StripJet
noncomputable section

theorem split_path (l n t : ℕ) (x : Plane) :
    path (l+n) t x = path n (t+l) (path l t x) ∧
    (safe (l+n) t x ↔ safe l t x ∧ safe n (t+l) (path l t x)) := by
  induction l generalizing t x with
  | zero => simp [path,safe]
  | succ l ih =>
    rw [Nat.succ_add,show t+l.succ = (t+1)+l by omega]
    simp only [path,safe, and_assoc]
    exact ⟨(ih _ _).1,and_congr_right fun _ => (ih _ _).2⟩

theorem subset_box {a b : Box} {x : ℝ} (h : within a b = true) (hx : In a x) : In b x := by
  rw [within,decide_eq_true_eq] at h
  exact ⟨(show (b.lo:ℝ) ≤ a.lo by exact_mod_cast h.1).trans hx.1,
    hx.2.trans (by exact_mod_cast h.2)⟩

theorem reassign {a b : Jet} {x : Plane} {f : Plane → ℝ} (ha : Tracks x a f)
    (h : a.ok = true) (v : within a.v b.v = true)
    (p : within (a.d 0) (b.d 0) = true) (q : within (a.d 1) (b.d 1) = true) :
    Tracks x b f := by
  refine fun _ => ⟨subset_box v (ha h).1,(ha h).2.1,fun i => ?_⟩
  cases i
  · exact subset_box p ((ha h).2.2 false)
  · exact subset_box q ((ha h).2.2 true)

variable {m n : ℕ} {u : State} {test : State → Bool} {x : Plane}

theorem through {f : Plane → Plane}
    (h : Pass true test m n u) (hv : Valid u) (ht : Both x u f) :
    safe m n (f x) ∧ ∃ w, test w = true ∧ Valid w ∧ Both x w (fun y => path m n (f y)) := by
  induction h generalizing f with
  | last h => exact compose h hv ht
  | @link l t u w r h _ ih =>
    obtain ⟨hs,b,hb,hb',hz⟩ := compose h hv ht
    simp only [handoff,encloses,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hb
    obtain ⟨⟨hvalid,hval⟩,⟨⟨hp,hq⟩,hd⟩,he⟩ := hb
    have hp' : Both x w (fun y => path l t (f y)) :=
      ⟨reassign hz.1 hb'.1 hval.1 hp hq,reassign hz.2 hb'.2 hval.2 hd he⟩
    obtain ⟨hs',b',hb₁,hb₂,hb₃⟩ := ih hvalid hp'
    refine ⟨(split_path _ _ _ _).2.mpr ⟨hs,hs'⟩,b',hb₁,hb₂,?_⟩
    have e : (fun y => path (l+r) t (f y)) = (fun y => path r (t+l) (path l t (f y))) :=
      funext fun _ => (split_path _ _ _ _).1
    rw [e]
    exact hb₃

theorem value_pass (h : Pass false test m n u) (hv : Valid u)
    (ht : Both x u id) :
    safe m n x ∧ ∃ w, test w = true ∧ In w.1.v (path m n x).1 ∧ In w.2.v (path m n x).2 := by
  induction h generalizing x with
  | last h =>
    obtain ⟨hs,b,hb,hb',hz⟩ := compose h hv ht
    exact ⟨hs,b,hb,(hz.1 hb'.1).1,(hz.2 hb'.2).1⟩
  | @link l t u w r h _ ih =>
    obtain ⟨hs,b,hb,hb',hz⟩ := compose h hv ht
    simp only [handoff,encloses,Bool.not_false,Bool.true_or,Bool.and_true,Bool.and_eq_true] at hb
    have h₁ := subset_box hb.2.1 (hz.1 hb'.1).1
    have h₂ := subset_box hb.2.2 (hz.2 hb'.2).1
    obtain ⟨hs',hw⟩ := ih (x:=path l t x) ⟨rfl,rfl⟩ ⟨first h₁,second h₂⟩
    rw [(split_path l r t x).1]
    exact ⟨(split_path _ _ _ _).2.mpr ⟨hs,hs'⟩,hw⟩

end
end TriOctagon.Tube
