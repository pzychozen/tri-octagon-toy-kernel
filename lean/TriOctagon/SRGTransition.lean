module

public import TriOctagon.SRGEuler
public import TriOctagon.SRGInnerGap

/-!
# Four starts become three at consecutive steps

An event specifies one squared height, the least for both questions.
The ordered count is the cardinality of the *geometric* fibre there.
Changing k compares separate progressions.
-/

@[expose] public section
namespace TriOctagon.SRGTransition
open TriOctagon.SRGHilbert TriOctagon.SRGShared TriOctagon.SRGClosest
open TriOctagon.SRGEuler

variable {k n u v q : ℕ}

def Both (k q count : ℕ) : Prop :=
  IsLeast {h : ℝ | Shared k h} (Real.sqrt (q : ℝ)) ∧
  IsLeast {p | Over k p} q ∧
  (fiber k (Real.sqrt (q : ℝ))).ncard = count

def FourThree (k : ℕ) : Prop :=
  ∃ h j : ℝ, IsLeast {z : ℝ | Shared k z} h ∧
    IsLeast {z : ℝ | Shared (k+1) z} j ∧
    (fiber k h).ncard = 4 ∧ (fiber (k+1) j).ncard = 3

def inner (k n : ℕ) : ℕ := 1 + k * (n+1)
def beforeSq (k n : ℕ) : ℕ := firstSq k (n-1) (n+1)

theorem both_at (hk : 1 < k) (hc : Closest k u v) (hu : 1 < u) (hv : 1 < v) :
    Both k (firstSq k u v) (if u = v then 3 else 4) := by
  refine ⟨first_least hk hc, (first_shared_agrees hk hc).mpr ?_, first_count hk hc⟩
  intro hp
  have lt := Nat.mul_lt_mul_of_pos_left hv (show 0 < u by omega)
  rcases hp.eq_one_or_self_of_dvd u ⟨v,hc.1.symm⟩ with e|e <;>
    have := hc.1 <;> rw [mul_one] at lt <;> omega

theorem before_pair (hn : 2 ≤ n) (e : k+2 = n^2) : Closest k (n-1) (n+1) := by
  have s : n-1+1 = n := by omega
  refine SRGInnerGap.near_closest ?_ (by omega) (by omega)
  nlinarith [congrArg (fun z : ℕ => z*(n+1)) s]

theorem after_pair (e : k+2 = n^2) : Closest (k+1) n n :=
  SRGInnerGap.near_closest (by nlinarith) le_rfl (by omega)

theorem four_before (hn : 3 ≤ n) (e : k+2 = n^2) : Both k (beforeSq k n) 4 := by
  have h := both_at (by nlinarith : 1 < k) (before_pair (by omega) e) (by omega) (by omega)
  rwa [ite_eq_right (by omega : n-1 ≠ n+1)] at h

theorem three_after (hn : 2 ≤ n) (e : k+2 = n^2) :
    Both (k+1) (inner (k+1) n ^ 2) 3 := by
  have h := both_at (by nlinarith : 1 < k+1) (after_pair e) (by omega) (by omega)
  have p : firstSq (k+1) n n = inner (k+1) n ^ 2 := by
    unfold firstSq inner
    rw [show k+1+1 = n*n by nlinarith]
    have q : 1+(k+1)*(n+1) = n*(k+1+n) := by nlinarith
    rw [q]
    ring
  rwa [ite_eq_left rfl, p] at h

theorem transition (hn : 3 ≤ n) (e : k+2 = n^2) :
    Both k (beforeSq k n) 4 ∧ Both (k+1) (inner (k+1) n ^ 2) 3 :=
  ⟨four_before hn e, three_after (by omega) e⟩

theorem four_three_iff (hk : 2 ≤ k) :
    FourThree k ↔ ∃ n : ℕ, 2 ≤ n ∧ k+2 = n^2 := by
  constructor
  · rintro ⟨_,j,_,least,_,three⟩
    have t : IsLeast {z : ℝ | (fiber (k+1) z).ncard = 3} j :=
      ⟨three,fun _ h => least.2 (triple_shared h)⟩
    obtain ⟨n,e⟩ := (same_first_iff (by omega) least).mp t
    refine ⟨n,?_,e⟩
    by_contra! hn
    have := Nat.pow_le_pow_left (show n ≤ 1 by omega) 2
    omega
  · rintro ⟨n,hn,e⟩
    obtain ⟨g,_,b⟩ := three_after hn e
    have c := before_pair hn e
    have a := first_count hk c
    rw [ite_eq_right (by omega : n-1 ≠ n+1)] at a
    exact ⟨_,_,first_least hk c,g,a,b⟩

theorem two_to_three : FourThree 2 :=
  (four_three_iff (by decide : 2 ≤ 2)).mpr ⟨2,by decide,by decide⟩

theorem no_over_two (z : ℕ) : ¬Over 2 z := by
  classical
  intro h
  have ex : ∃ s : ℕ, Over 2 s := ⟨z,h⟩
  have m : IsLeast {s | Over 2 s} (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ hs => Nat.find_min' ex hs⟩
  obtain ⟨i,_,hi,li,_⟩ := ((inverse_residue_minimum (by decide : 1<2)).mp m).1
  omega

theorem inner_marks (hn : 2 ≤ n) (e : k+2 = n^2) :
    let a := L k (1+(n-1))
    let b := L k (1+(n+1))
    (a,b) ∈ fiber k (Real.sqrt (beforeSq k n : ℝ)) ∧
    (b,a) ∈ fiber k (Real.sqrt (beforeSq k n : ℝ)) ∧
    position a b = -(k:ℝ) ∧ position b a = (k:ℝ) ∧
    radius a b = (inner k n : ℝ) := by
  dsimp only
  unfold beforeSq
  rw [first_fiber (by nlinarith) (before_pair hn e)]
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩ <;>
    simp only [SRGClosest.L, inner, position, radius] <;>
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] <;> ring

theorem after_mark (hn : 2 ≤ n) (e : k+2 = n^2) :
    (inner (k+1) n, inner (k+1) n) ∈ fiber (k+1) (inner (k+1) n : ℝ) ∧
    inner (k+1) n = inner k n + n+1 := by
  constructor
  · have h := first_fiber (by nlinarith : 1 < k+1) (after_pair e)
    have p : firstSq (k+1) n n = inner (k+1) n ^ 2 := by
      unfold firstSq inner
      rw [show k+1+1 = n*n by nlinarith]
      rw [show 1+(k+1)*(n+1) = n*(k+1+n) by nlinarith]
      ring
    rw [p,Nat.cast_pow,Real.sqrt_sq (by positivity)] at h
    rw [h]
    have a : inner (k+1) n = L (k+1) (1+n) := by unfold inner L; ring
    rw [a]
    simp
  · unfold inner
    ring

theorem pythagorean (hn : 2 ≤ n) (e : k+2 = n^2) :
    beforeSq k n + k^2 = inner k n ^ 2 := by
  obtain ⟨h,_,p,_,r⟩ := inner_marks hn e
  have a := (mem_pair.mp h).2.2
  have d := (coordinates (L k (1+(n-1))) (L k (1+(n+1)))).2.2
  rw [p,r,← Nat.cast_mul,a] at d
  have z : (beforeSq k n : ℝ) + (k:ℝ)^2 = (inner k n : ℝ)^2 := by linarith
  exact_mod_cast z

/-- The missing vertical height lies in a shrinking interval just below
(n-1)/2. Keeping the lower bound multiplied out avoids division by n. -/
theorem vertical_bounds (hn : 2 ≤ n) (e : k+2 = n^2) :
    let d := (inner k n : ℝ) - Real.sqrt (beforeSq k n : ℝ)
    (n:ℝ)*(n-1:ℝ)-1 < 2*n*d ∧ 2*d < (n:ℝ)-1 := by
  let h := Real.sqrt (beforeSq k n : ℝ)
  let R : ℝ := inner k n
  have ht : h^2 + (k:ℝ)^2 = R^2 := by
    unfold h R
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast pythagorean hn e
  have nb : (2:ℝ) ≤ n := by exact_mod_cast hn
  have eq : (k:ℝ)+2 = (n:ℝ)^2 := by exact_mod_cast e
  have form : R = 1 + (k:ℝ)*(n+1) := by unfold R inner; push_cast; rfl
  change (n:ℝ)*(n-1:ℝ)-1 < 2*n*(R-h) ∧ 2*(R-h) < (n:ℝ)-1
  have d : ((n:ℝ)-1)*R = (k:ℝ)^2 + k + n - 1 := by
    rw [form]
    nlinarith only [congrArg (fun s : ℝ => (k:ℝ)*s) eq]
  have hr : 0 < R := by unfold R inner; positivity
  constructor
  · have z : (2*n*(R-h)-((n:ℝ)*(n-1:ℝ)-1))*R =
        (n:ℝ)-1+n*(R-h)^2 := by
      nlinarith only [form,eq,congrArg (fun s : ℝ => (n:ℝ)*s) d,
        congrArg (fun s : ℝ => (n:ℝ)*s) ht]
    have b : 0 < (n:ℝ)-1+n*(R-h)^2 := by
      exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
    by_contra! w
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr w) hr.le
    linarith
  · have h0 : 0 ≤ h := Real.sqrt_nonneg _
    by_contra! w
    have z := mul_self_le_mul_self h0 (show h ≤ R-((n:ℝ)-1)/2 by linarith)
    nlinarith only [eq,d,ht,z,nb,sq_nonneg (n:ℝ)]

theorem steps_322_323 : Both 322 37338477 4 ∧ Both 323 (6138^2) 3 :=
  transition (n := 18) (k := 322) (by decide) (by decide)

end TriOctagon.SRGTransition
