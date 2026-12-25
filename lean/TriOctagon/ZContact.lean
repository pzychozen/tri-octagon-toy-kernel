module

public import TriOctagon.ZFaces

/-! Four complete updates of the unmodified native map, followed by finite section tests. -/
@[expose] public section
namespace TriOctagon.ZContact
open Boxes ZSeed ZInterval ZRead ZBand ZFaces ZTable ZStep Native Enclose

set_option maxRecDepth 6500
set_option maxHeartbeats 7000000

def dotB (p q : Cell) := plus (times p.1 q.1) (times p.2 q.2)
theorem projection {b c : Cell} {p q : XY} (hb : Bounds b p) (hc : Bounds c q) :
    In (dotB b c) (proj p q) :=
  (hb.1.mul hc.1).add (hb.2.mul hc.2)

def Apart (b : Triple Box) (m n k : ℤ) :=
  let f := (int m,int n)
  let t := over (int k) 1000
  lt t (dotB f (flat b)) ∧ ∀ i : Fin 6,
    lt (dotB f (corner i 1 b.2.2)) t ∧ lt (dotB f (corner i 2 b.2.2)) t
instance (b : Triple Box) (m n k : ℤ) : Decidable (Apart b m n k) := by
  unfold Apart
  infer_instance

theorem exterior {b : Triple Box} {z : Point} (hz : Inside b z)
    (m n k : ℤ) (hk : 0 ≤ k) (ha : Apart b m n k) : z ∉ band := by
  have hf : Bounds (int m,int n) (m,n) := ⟨exactInt m,exactInt n⟩
  have ht := (exactInt k).div (show (0:ℤ) < 1000 by decide)
  apply separate (f := ((m:ℝ),(n:ℝ))) (b := (k:ℝ)/(1000:ℤ)) (by positivity) _
    (less ht (projection hf (plane hz)) ha.1)
  intro i
  exact ⟨(less (projection hf (corners hz.2.2 i 1)) ht (ha.2 i).1).le,
    (less (projection hf (corners hz.2.2 i 2)) ht (ha.2 i).2).le⟩

theorem second {z : Point} (hz : Inside (reading 2) z) : z ∉ band :=
  exterior hz (-1) (-2) 335 (by decide) (by decide +kernel)
theorem third {z : Point} (hz : Inside (reading 3) z) : z ∉ band :=
  exterior hz 0 (-1) 132 (by decide) (by decide +kernel)
theorem fourth {z : Point} (hz : Inside (reading 4) z) : z ∉ band :=
  exterior hz (-2) 3 451 (by decide) (by decide +kernel)

def InPrism (z : Point) :=
  -h < z.2.2 ∧ z.2.2 < h ∧ ∀ n : XY, n.1^2 + n.2^2 = 1 → proj n (xy z) < rad

theorem prism {i : Fin 5} (hi : i ≠ 0) {z : Point} (hz : Inside (reading i) z) :
    InPrism z := by
  have hh : 0.2 < h := by
    exact less (b := over (int 2) 10) (by norm_num [In,over,int,S]) h_bound (by decide +kernel)
  have hr : 0.2 < rad := by
    exact less (b := over (int 2) 10) (by norm_num [In,over,int,S]) rad_bound (by decide +kernel)
  obtain ⟨hw,hx,_⟩ := bounds hz
  have H : -h < z.2.2 ∧ z.2.2 < h ∧ radius z < rad := by
    fin_cases i <;> try exact (hi rfl).elim
    all_goals norm_num [rows,within] at hw hx
    all_goals exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨H.1,H.2.1,fun n hn => lt_of_le_of_lt ?_ H.2.2⟩
  apply Real.le_sqrt_of_sq_le
  simp only [proj,xy]
  nlinarith [congrArg (fun r : ℝ => r*(z.1^2+z.2.1^2)) hn, sq_nonneg (n.1*z.2.1 - n.2*z.1)]

theorem certificate {e g l : ℝ} {k : Wells 3} (p : Config e g l k)
    {q : State 3} (hq : Near q) :
    let z := fun i : Fin 5 => observation i ((step e g l k)^[i.val] q)
    (∀ i, Table i (z i)) ∧ (∀ i, i ≠ 0 → InPrism (z i)) ∧
    h < (z 0).2.2 ∧ z 1 ∈ interior band ∧ z 2 ∉ band ∧ z 3 ∉ band ∧ z 4 ∉ band :=
  ⟨four_updates p hq, fun i hi => prism hi (uniform p hq i),
   less h_bound (uniform p hq 0).2.2 (by decide +kernel),
   first (uniform p hq 1), second (uniform p hq 2),
   third (uniform p hq 3), fourth (uniform p hq 4)⟩

end TriOctagon.ZContact
