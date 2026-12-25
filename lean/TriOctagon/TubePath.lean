module

public import TriOctagon.TubeMap
public import TriOctagon.ReturnClock

/-! Composition of the checked steps. Keep a proof of chart validity for
every step, so the coordinates can be pushed back to the actual torus. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes StripJet ReturnBox
noncomputable section

def drive (n : ℕ) := Fading.H (n/10)/320
def path : ℕ → ℕ → Plane → Plane
  | 0, _, x => x
  | m+1, n, x => path m (n+1) (chartStep (drive n) x)

def safe : ℕ → ℕ → Plane → Prop
  | 0, _, _ => True
  | m+1, n, x => Good (drive n) x ∧ safe m (n+1) (chartStep (drive n) x)

def future : ℕ → ℕ → Fading.Point → Fading.Point
  | 0, _, p => p
  | m+1, n, p => future m (n+1) (Fading.advance (1/32) n p)

def Valid (u : State) := u.1.ok = true ∧ u.2.ok = true
theorem validated {v : State} {k : Box} (h : guard k v = true) : Valid (next k v) := by
  simp only [guard,Bool.and_eq_true] at h
  exact ⟨h.1.2,h.2⟩

theorem compose {m n : ℕ} {f : Plane → Plane} {u : State} {x : Plane} {test : State → Bool}
    (h : steps ReturnClock.k m n u test = true) (hv : Valid u) (ht : Both x u f) :
    safe m n (f x) ∧ ∃ w, test w = true ∧ Valid w ∧ Both x w (fun y => path m n (f y)) := by
  induction m generalizing n f u with
  | zero => exact ⟨trivial,u,h,hv,ht⟩
  | succ m ih =>
    rw [steps,Bool.and_eq_true] at h
    obtain ⟨hp,ha⟩ := compute ht (ReturnClock.at_frame n) h.1 hv.1
    obtain ⟨hr,hw⟩ := ih h.2 (validated h.1) ha
    exact ⟨⟨hp,hr⟩,hw⟩

theorem replay {ι : Plane → Fading.Point}
    (hs : ∀ n x, Good (drive n) x →
        Fading.advance (1/32) n (ι x) = ι (chartStep (drive n) x))
    {m n : ℕ} {x : Plane} (h : safe m n x) : future m n (ι x) = ι (path m n x) := by
  induction m generalizing n x with
  | zero => rfl
  | succ m ih =>
    rw [safe] at h
    rw [future,hs n x h.1,path,ih h.2]

theorem linear (D : Plane →L[ℝ] ℝ) (x : Plane) :
    |D x| ≤ |D (1,0)| * |x.1| + |D (0,1)| * |x.2| := by
  have e : D x = D (x.1 • ((1,0):Plane) + x.2 • ((0,1):Plane)) := by
    congr 1
    ext <;> simp
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm |x.1|,mul_comm |x.2|]

end
end TriOctagon.Tube
