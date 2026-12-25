module

public import TriOctagon.StripCase

/-! Independent endpoint check. The five cells below encode exactly the stored
M3 Up endpoints with a common 2^306 denominator. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripEndpoint
open Strip StripGraph StripNewton StripCase Matrix Alternating Metric

def U : Fin 5 → Cell := ![
  (-7937408010220121681570219248727438672741758127357490252648887780367433512565009162467911685,
   -7928197976711211116277183928672601280012948294269259089544046220752704806862595622886925847),
  (-8306679536105434695267499103520469923646115752725879027432555595503973647058197284970064452,
   -8297177653882321850118646224255264814292842345999459486692623763454051789018089029991719940),
  (-10124177925410582807543635870233468212179890057122560460262423685086975304160566435541601292,
   -10113092566217692156679307269007577974502266996552282364987352442052521037980236918383453320),
  (-1324647944783382019611336442989483152594886107045335949485144874213077291614310475231699161,
   -1321783789155448300126253174687651163054750983870625966996625247958283184582720137597864771),
  (56991754247339913773604396435063186751106762632124172465918209025353657954140086962187968616,
   57017828307836995195508632539874826791568221427563096449926351623105394034777057672027116104)]

def scaleM3 : ℝ := 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064
def Up (z : V) := ∀ i, ((U i).1:ℝ) < z i * scaleM3 ∧ z i * scaleM3 < ((U i).2:ℝ)
def endInt : Fin 5 → ℤ := ![-60848236458,-63679599080,-77614572121,-10149672446,437252888036]
def target : V := fun i => (endInt i:ℝ)/10^12
def endpoint : Region :=
  ⟨fun i => ⟨endInt i * 10^18,endInt i * 10^18⟩, billion 372476394 372476395⟩

def yBox : Strip.Box := fun i _ =>
  let v := (jac endpoint i).v
  let z := (endpoint.X i).lo
  if i.val < 3 then (v.lo-z,v.hi-z) else (-v.hi-z,-v.lo-z)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem test :
    (∀ i : Site, (rad endpoint i).ok = true ∧ 0 < (rad endpoint i).v.lo) ∧
    ∀ i, (jac endpoint i).ok = true ∧
      10^6 * magnitude (product (pt A) yBox i 0) ≤ 2 * (S * Boxes.S) := by
  decide +kernel

theorem member : target ∈ domain := by
  change dist target c ≤ r₀
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num [r₀])).mpr
  intro i
  fin_cases i <;> norm_num [Pi.sub_apply,c,target,r₀,center,endInt,Real.norm_eq_abs]

theorem strict {z : V} (h : dist z target ≤ 3/10^6) : Up z := by
  rw [dist_eq_norm] at h
  intro i
  have ht := (norm_le_pi_norm (z-target) i).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at ht
  fin_cases i <;> norm_num [U,target,endInt,scaleM3] at ht ⊢ <;>
    constructor <;> linarith only [ht.1,ht.2]

variable {u : BranchChart.U} {m : ℝ} {z : V}

theorem bounds (h : Seed u m) : Input endpoint (paper u m (1/200)) target := by
  have hp := h.params (μ:=1/200) (by norm_num [window])
  refine ⟨hp.u,hp.k,?_,hp.ε,hp.g,?_,test.1⟩
  · have hm : Boxes.In (tight 433409350896376) m := convertBox h.2 (by decide +kernel)
    have hr := ZInterval.reciprocal hm (by decide +kernel)
    norm_num [Boxes.In,tight,ZInterval.invert,Boxes.S] at hr
    norm_num [paper,endpoint,billion,Boxes.In,Boxes.S,one_div]
    constructor <;> linarith only [hr.1,hr.2]
  · intro i
    norm_num [Boxes.In,endpoint,target,Boxes.S]
    constructor <;> linarith

theorem enclosure (h : Seed u m) :
    Held yBox Boxes.S (fun i _ => residual (paper u m (1/200)) target i) := by
  intro i _
  have hh := ((bounds h).row i (test.2 i).1).1
  have he : target i * Boxes.S = ((endpoint.X i).lo:ℝ) :=
    le_antisymm ((bounds h).state i).2 ((bounds h).state i).1
  simp only [In,yBox,StripNewton.residual,Pi.sub_apply,BranchChart.reflect_coord,sub_mul,he]
  split
  · simp only [Int.cast_sub,sub_le_sub_iff_right]
    exact hh
  · simp only [Int.cast_sub,Int.cast_neg,neg_mul,sub_le_sub_iff_right,neg_le_neg_iff]
    exact ⟨hh.2,hh.1⟩

theorem error (h : Seed u m) :
    dist (update (paper u m (1/200)) target) target ≤ 2/10^6 := by
  have hh := combine (exactQ A) (enclosure h)
  rw [dist_eq_norm,update,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  change ‖((real A) *ᵥ residual (paper u m (1/200)) target) i‖ ≤ _
  rw [Real.norm_eq_abs]
  have hp : (0:ℝ) < ((S*Boxes.S:ℤ):ℝ) := by norm_num [S,Boxes.S]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul]
  let L := product (pt A) yBox i 0
  have hi : In L (((real A) *ᵥ residual (paper u m (1/200)) target) i * ((S*Boxes.S:ℤ):ℝ)) :=
    hh i 0
  have hk : (10:ℝ)^6 * (magnitude L:ℝ) ≤ 2 * ((S*Boxes.S:ℤ):ℝ) :=
    by exact_mod_cast (test.2 i).2
  refine le_trans (b := (magnitude L:ℝ)) ?_ ?_
  · rw [magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hi.1),hi.2.trans (le_max_right _ _)⟩
  · rw [abs_of_pos hp]
    linarith only [hk]

theorem endpoint_inside (h : Seed u m) (hz : z ∈ domain)
    (he : BranchChart.q (paper u m (1/200)) z = reflect z) : Up z := by
  have hp := h.params (μ:=1/200) (by norm_num [window])
  have hl := hp.lip hz member
  rw [(hp.fixed_iff _).mpr he] at hl
  apply strict
  linarith only [hl,error h,dist_triangle z (update (paper u m (1/200)) target) target]

theorem endpoint_identification (h : Seed u m) {p : V}
    (hu : ∀ y, Up y → BranchChart.q (paper u m (1/200))
      (BranchChart.q (paper u m (1/200)) y) = y → y = p) :
    p ∈ domain ∧ Up p ∧ BranchChart.q (paper u m (1/200)) p = reflect p := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := (h.params (μ:=1/200) (by norm_num [window])).existsUnique
  have ht := endpoint_inside h hx he
  rw [← hu x ht (by rw [he,BranchChart.equivariant,he,involution])]
  exact ⟨hx,ht,he⟩

end TriOctagon.StripEndpoint
