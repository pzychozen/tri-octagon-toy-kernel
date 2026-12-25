module

public import TriOctagon.CriticalGrid

/-! A narrower host bracket inside the accepted M2 box. The integer centers
are candidates only. Lean verifies both residual signs at all three sites. -/
@[expose] public section
namespace TriOctagon.CriticalHost
open Strip CriticalGrid
open FlipArithmetic (Site U E val Host)
open FlipJet (Mu aligned host_model pos slope aligned_diff d_bounds real_d sumR)

def scale : ℤ := 2^1536
theorem scale_pos : 0 < scale := by decide +kernel

def center (i : Site) : ℤ :=
  if i = 0 then
    3746753096392338708495085520980354751708027237480822762328198941055109964778906503189310229039730678978712979396911626082563802213847483010778860705998337235943539934645862114026088343661587483754801342112594202335971522605234095413423287607361643308608116817279718788488915119318279890006240044537000971558976382952594502412012975217801686897357980588099658690390522502983374039057237821879009104279288992659767177587962335208122241650329501504964693475160793366
  else if i = 1 then
    3792436506924111361754816491388029892421081554273998958535572797714228925658958215247448704705244193649909966795129636878587539538208331004591034530356561761149235286210046817407496200496125506543284180632073856872573742180916873332589997150566028335744171848537245357301200031149079264669562364471404634861033522620906738539914860941749199602313278256893694118469939632488322553613320776671108455993694749779425854247371533697632795100801180316753150342520537753
  else
    5027767038238232938243845699132856369200955750284679408786680347864437479077481258975620866083419315240241951179467279152193930571915136870995771817426574832964310637621775842108103899467235657693084696056921506605341557061772394754715251586992047715354725127356482799372984151334325171376200818294468301756056685978954278302593360805714062531461445530109806137269766614025933320019398134377205328211560651802682686571647416814859931842032548937415222368847774613

def lo (i : Site) := center i - 65536
def hi (i : Site) := center i + 65536
def box (i : Site) : Cell := (lo i,hi i)
def point (a : Site → ℤ) (i : Site) : Cell := (a i,a i)
noncomputable def state (a : Site → ℤ) : U := fun i => (a i:ℝ)/scale
def residual (i : Site) : E := FlipJet.M FlipJet.u i - FlipJet.u i

theorem residual_value (x : U) (i : Site) : val x (residual i) = aligned x i - x i := by
  rw [← host_model]
  simp only [residual,FlipArithmetic.val_sub,FlipJet.M,FlipArithmetic.val_add,
    FlipArithmetic.val_mul,FlipJet.sum,FlipJet.g_val,FlipJet.u,FlipArithmetic.val_coord,Mu,sumR]

theorem point_mem (a : Site → ℤ) (i : Site) : In (point a i) (state a i*scale) := by
  have hp : (0:ℝ) < scale := by exact_mod_cast scale_pos
  simp [In,point,state,div_mul_cancel₀ _ hp.ne']

theorem test : (∀ i, enclosed scale (point lo) (.coord i) T (StripCase.hostM2 i)) ∧
    (∀ i, enclosed scale (point hi) (.coord i) T (StripCase.hostM2 i)) ∧
    (∀ i, enclosed scale (point lo) (residual i) 1 (0,1)) ∧
    (∀ i, enclosed scale (point hi) (residual i) 1 (-1,0)) := by
  decide +kernel

/-- One-sided fixed point comparison for subsolutions and supersolutions. -/
theorem compare {x y : U} (hx : Host x) (hy : Host y) (fx : x ≤ aligned x)
    (fy : aligned y ≤ y) : x ≤ y := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j-y j) Finset.univ_nonempty
  have hh (j : Site) : x j-y j ≤ x i-y i := hi j (Finset.mem_univ j)
  have he := (sub_le_sub (fx i) (fy i)).trans_eq (aligned_diff x y i)
  have hle : x i ≤ y i := by
    by_contra! hab
    have hy' := (d_bounds hy i).1
    rw [real_d] at hy'
    have hs : slope x y i ≤ 1/10 := by
      unfold FlipJet.slope
      nlinarith only [hy',mul_le_mul_of_nonneg_left hab.le (pos hx i).le,
        mul_le_mul_of_nonneg_right hab.le (pos hy i).le]
    unfold sumR at he
    linarith only [he,hh 0,hh 1,hh 2,hab,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab.le)]
  intro j
  linarith only [hh j,hle]

theorem bracket {x : U} (hx : Host x) (fx : Mu x x = x) :
    ∀ i, In (box i) (x i*scale) := by
  obtain ⟨ha,hb,hc,hd⟩ := test
  have hl : Host (state lo) := fun i =>
    enclose scale_pos (point_mem lo) (by decide +kernel) (ha i)
  have hu : Host (state hi) := fun i =>
    enclose scale_pos (point_mem hi) (by decide +kernel) (hb i)
  have fl : state lo ≤ aligned (state lo) := by
    intro i
    have h := (enclose scale_pos (point_mem lo) (by decide) (hc i)).1
    simpa [residual_value] using h
  have fu : aligned (state hi) ≤ state hi := by
    intro i
    have h := (enclose scale_pos (point_mem hi) (by decide) (hd i)).2
    simpa [residual_value] using h
  have hf := (host_model x).symm.trans fx
  have hp : (0:ℝ) < scale := by exact_mod_cast scale_pos
  intro i
  exact ⟨(div_le_iff₀ hp).mp (compare hl hx fl hf.le i),
    (le_div_iff₀ hp).mp (compare hx hu hf.ge fu i)⟩

end TriOctagon.CriticalHost
