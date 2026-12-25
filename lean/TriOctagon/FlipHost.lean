module

public import TriOctagon.FlipBlock
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints

/-! Independent proof of the M2 host in the accepted exact dyadic box. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FlipJet
open FlipArithmetic Strip StripCase

def lower : U := fun i => (hostM2 i).1 / (T:ℝ)
def upper : U := fun i => (hostM2 i).2 / (T:ℝ)
def wellR (i : Site) : ℝ := if i = 0 then 1 else if i = 1 then
  12208964704604097 / 10000000000000000 else 635310346037241 / 100000000000000
def aligned (x : U) : U := fun i =>
  x i + x i*(wellR i - x i^2)/20 + (sumR x-3*x i)/5

theorem host_iff (x : U) : Host x ↔ ∀ i, x i ∈ Set.Icc (lower i) (upper i) := by
  have ht : (0:ℝ) < T := by norm_num [T]
  simp only [Host,In,Set.mem_Icc,lower,upper,div_le_iff₀ ht,le_div_iff₀ ht]

theorem endpoints : lower ≤ upper ∧ lower ≤ aligned lower ∧ aligned upper ≤ upper := by
  have sites : ∀ i : Site, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have h₁ : (1:Site) ≠ 0 := by decide
  have h₂ : (2:Site) ≠ 0 := by decide
  have h₃ : (2:Site) ≠ 1 := by decide
  refine ⟨?_,?_,?_⟩ <;> intro i <;> rcases sites i with rfl|rfl|rfl <;>
    norm_num [lower,upper,aligned,wellR,sumR,hostM2,T,h₁,h₂,h₃]

theorem real_d (x : U) (i : Site) :
    val x (d i) = 3/5+(3*x i^2-wellR i)/20 := by
  have hk : val x (k i) = wellR i := by
    unfold k wellR
    split_ifs <;> norm_num [val]
  have he : val x eps = 1/20 := by norm_num [eps,val]
  rw [d,val_add,val_mul,val_mul,val_sub,val_mul,sq,val_mul,hk,g_val,he,val_nat]
  simp only [u,val_coord]
  norm_num
  ring

def slope (x y : U) (i : Site) := 2/5 + (wellR i-(x i^2+x i*y i+y i^2))/20

theorem aligned_diff (x y : U) (i : Site) :
    aligned x i - aligned y i =
    slope x y i * (x i-y i) + (sumR x-sumR y)/5 := by
  unfold aligned slope
  ring

theorem aligned_mono {x y : U} (hx : Host x) (hy : Host y) (hle : x ≤ y) :
    aligned x ≤ aligned y := by
  intro i
  rw [← sub_nonneg,aligned_diff]
  have hy' := (d_bounds hy i).2
  rw [real_d] at hy'
  have hs : 0 ≤ slope y x i := by
    unfold slope
    nlinarith only [hy',mul_le_mul_of_nonneg_left (hle i) (pos hx i).le,
      mul_le_mul_of_nonneg_right (hle i) (pos hy i).le]
  have hh : sumR x ≤ sumR y := add_le_add (add_le_add (hle 0) (hle 1)) (hle 2)
  exact add_nonneg (mul_nonneg hs (sub_nonneg.mpr (hle i)))
    (div_nonneg (sub_nonneg.mpr hh) (by norm_num))

theorem aligned_compare {x y : U} (hx : Host x) (hy : Host y)
    (fx : aligned x = x) (fy : aligned y = y) : x ≤ y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j-y j) Finset.univ_nonempty
  have hh (j : Site) : x j-y j ≤ x i-y i := hi j (Finset.mem_univ j)
  have he := aligned_diff x y i
  rw [fx,fy] at he
  have hle : x i ≤ y i := by
    by_contra! hab
    have hy' := (d_bounds hy i).1
    rw [real_d] at hy'
    have hs : slope x y i ≤ 1/10 := by
      unfold slope
      nlinarith only [hy',mul_le_mul_of_nonneg_left hab.le (pos hx i).le,
        mul_le_mul_of_nonneg_right hab.le (pos hy i).le]
    unfold sumR at he
    linarith only [he,hh 0,hh 1,hh 2,hab,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab.le)]
  intro j
  linarith only [hh j,hle]

theorem unique_host : ∃! x : U, Host x ∧ aligned x = x := by
  obtain ⟨hl,he,he'⟩ := endpoints
  have h₁ : Host lower := (host_iff _).mpr fun i => ⟨le_rfl,hl i⟩
  have h₂ : Host upper := (host_iff _).mpr fun i => ⟨hl i,le_rfl⟩
  have invariant (x : U) (hx : Host x) : Host (aligned x) := by
    have hp := (host_iff _).mp hx
    exact (host_iff _).mpr fun i =>
      ⟨(he i).trans (aligned_mono h₁ hx (fun j => (hp j).1) i),
       (aligned_mono hx h₂ (fun j => (hp j).2) i).trans (he' i)⟩
  let _ : ∀ i : Site, Fact (lower i ≤ upper i) := fun i => ⟨hl i⟩
  let Bx := ∀ i : Site, Set.Icc (lower i) (upper i)
  have mem (x : Bx) : Host (fun j => (x j).val) :=
    (host_iff _).mpr fun j => (x j).property
  let F : Bx →o Bx := {
    toFun := fun x i => ⟨aligned (fun j => (x j).val) i,
      (host_iff _).mp (invariant _ (mem x)) i⟩
    monotone' := fun {x y} h i => aligned_mono (mem x) (mem y) (fun j => h j) i }
  have hf : aligned (fun j => (F.lfp j).val) = (fun j => (F.lfp j).val) := by
    funext i
    exact congrArg Subtype.val (congrFun F.map_lfp i)
  refine ⟨_,⟨mem F.lfp,hf⟩,?_⟩
  rintro y ⟨hy,fy⟩
  exact le_antisymm (aligned_compare hy (mem F.lfp) fy hf) (aligned_compare (mem F.lfp) hy hf fy)

theorem host_model (x : U) : Mu x x = aligned x := by
  funext i
  have hk : val x (k i) = wellR i := by
    unfold k wellR
    split_ifs <;> norm_num [val]
  have he : val x eps = 1/20 := by norm_num [eps,val]
  unfold Mu aligned
  simp only [diag,val_sub,val_add,val_mul,hk,he,sq,u,val_coord,g_val,val_one]
  rw [val_nat]
  norm_num
  ring

/-- No outside host assumption or floating point value of the coefficient. -/
theorem pinned :
    ∃! x : U, Host x ∧ Mu x x = x ∧ 0.0865248497217 < val x c ∧
      val x c < 0.0865248497219 ∧ 0 < val x wx ∧ 0 < val x wy ∧ val x gamma < 0 := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := unique_host
  have hc := (coefficient_real hx).2.2
  refine ⟨x,⟨hx,(host_model x).trans fx,hc.1,hc.2,signals hx⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact hu y ⟨hy,(host_model y).symm.trans fy⟩

end TriOctagon.FlipJet
