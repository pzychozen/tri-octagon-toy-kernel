module

public import TriOctagon.Transport
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp

/-! Ridge closure in dimension three, by a finite dual pivot argument.
The input consists of generators P. A support is normalized to z·P = 1,
as appropriate with the origin in the interior. Repeated points are allowed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.RidgeClosure
open Shell

variable {ι : Type*} {P : ι → Point} {x y d g : Point}

def Feasible (P : ι → Point) (x : Point) := ∀ i, dot x (P i) ≤ 1
def Active (P : ι → Point) (x : Point) (i : ι) := dot x (P i) = 1

/-- The active generators span three linear dimensions. Since they lie
in a normalized support plane, this is affine dimension two there. -/
structure Facet (P : ι → Point) (x : Point) : Prop where
  valid : Feasible P x
  span : ∀ v, (∀ i, Active P x i → dot v (P i) = 0) → v = 0

def Tangent (P : ι → Point) (x d : Point) :=
  ∀ i, Active P x i → dot d (P i) ≤ 0

/-- A genuine supporting side of the facet. Two distinct points touch a
supporting line in the facet plane. The nonzero functional cannot vanish
on the whole facet, by the spanning condition. -/
def Side (P : ι → Point) (x : Point) (i j : ι) :=
  Active P x i ∧ Active P x j ∧ P i ≠ P j ∧
    ∃ d, d ≠ 0 ∧ Tangent P x d ∧ dot d (P i) = 0 ∧ dot d (P j) = 0

def Adjacent (P : ι → Point) (x y : Point) :=
  Facet P x ∧ Facet P y ∧ x ≠ y ∧
    ∃ i j, Active P x i ∧ Active P x j ∧ P i ≠ P j ∧ Active P y i ∧ Active P y j

theorem neg_dot (u v : Point) : dot (-u) v = -dot u v := by simp [dot]; ring
theorem sub_dot (u v w : Point) : dot (u-v) w = dot u w - dot v w := by simp [dot]; ring
theorem add_dot (u v w : Point) : dot (u+v) w = dot u w + dot v w := by simp [dot]; ring
theorem scalar_dot (a : ℝ) (u v : Point) : dot (a • u) v = a * dot u v := by simp [dot]; ring
theorem orth_left (u v : Point) : dot (cross u v) u = 0 := by simp [dot,cross]; ring
theorem orth_right (u v : Point) : dot (cross u v) v = 0 := by simp [dot,cross]; ring
theorem triple (u v w : Point) : cross u (cross v w) = dot u w • v - dot u v • w := by
  simp [dot,cross,Prod.ext_iff]
  exact ⟨by ring,by ring,by ring⟩

theorem tangent_sub (h : Feasible P y) : Tangent P x (y-x) := by
  intro i hi
  rw [sub_dot,hi]
  exact sub_nonpos.mpr (h i)

theorem separating (hx : Facet P x) (hd : d ≠ 0) :
    ∃ i, Active P x i ∧ dot d (P i) ≠ 0 := by
  by_contra! h
  exact hd (hx.span _ h)

theorem null_line {a b : Point} (ha : dot x a = 1) (hb : dot x b = 1) (hn : a ≠ b)
    (hda : dot d a = 0) (hdb : dot d b = 0)
    (hya : dot y a = 0) (hyb : dot y b = 0) : cross d y = 0 := by
  have hh (p : Point) (hp : dot x p = 1) (hdp : dot d p = 0) (hyp : dot y p = 0) :
      cross d y = dot x (cross d y) • p := by
    have hv : cross p (cross d y) = 0 := by
      rw [triple,show dot p d = dot d p by unfold dot; ring,
        show dot p y = dot y p by unfold dot; ring,hdp,hyp]
      simp
    have h := triple x p (cross d y)
    rw [hv,hp,one_smul,show cross x 0 = 0 by simp [cross]] at h
    exact (sub_eq_zero.mp h.symm).symm
  have he := (hh a ha hda hya).symm.trans (hh b hb hdb hyb)
  have hz : dot x (cross d y) = 0 := by
    by_contra h
    exact hn (smul_right_injective Point h he)
  rw [hh a ha hda hya,hz,zero_smul]

theorem collinear {u v : Point} (h : cross u v = 0) (p : Point) :
    dot p v • u = dot p u • v := by
  have hh := triple p u v
  rw [h,show cross p 0 = 0 by simp [cross]] at hh
  exact sub_eq_zero.mp hh.symm

theorem pairing_comm (u v : Point) : dot u v = dot v u := by unfold dot; ring

variable [Fintype ι]

/-- The first finite constraint met along a line. Zero travel is allowed. -/
theorem pivot (hx : Facet P x) (hd : Tangent P x d) (u : Point) (hu : u ≠ 0) :
    ∃ t : ℝ, ∃ i, Tangent P x (d+t • u) ∧ Active P x i ∧
      dot (d+t • u) (P i) = 0 ∧ dot u (P i) ≠ 0 := by
  classical
  have forward (v : Point) (hv : ∃ i, Active P x i ∧ 0 < dot v (P i)) :
      ∃ t : ℝ, ∃ i, Tangent P x (d+t • v) ∧ Active P x i ∧
        dot (d+t • v) (P i) = 0 ∧ 0 < dot v (P i) := by
    let S := Finset.univ.filter (fun i => Active P x i ∧ 0 < dot v (P i))
    have hS : S.Nonempty := by
      obtain ⟨i,hi⟩ := hv
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let ratio (i : ι) := -dot d (P i) / dot v (P i)
    obtain ⟨i,hi,hm⟩ := S.exists_min_image ratio hS
    obtain ⟨ha,hp⟩ := (Finset.mem_filter.mp hi).2
    have ht : 0 ≤ ratio i := div_nonneg (neg_nonneg.mpr (hd _ ha)) hp.le
    refine ⟨ratio i,i,?_,ha,?_,hp⟩
    · intro j hj
      rw [add_dot,scalar_dot]
      by_cases hg : 0 < dot v (P j)
      · have h := (le_div_iff₀ hg).mp (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hg⟩))
        linarith
      · exact add_nonpos (hd _ hj) (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hg))
    · unfold ratio
      rw [add_dot,scalar_dot,div_mul_cancel₀ _ hp.ne',add_neg_cancel]
  obtain ⟨i,hi,h⟩ := separating hx hu
  rcases h.lt_or_gt with h|h
  · obtain ⟨t,j,hj,ha,hz,hp⟩ := forward (-u) ⟨i,hi,by rw [neg_dot]; linarith⟩
    rw [smul_neg] at hj hz
    rw [neg_dot] at hp
    exact ⟨-t,j,by rwa [neg_smul],ha,by rwa [neg_smul],by linarith⟩
  · obtain ⟨t,j,hj,ha,hz,hp⟩ := forward u ⟨i,hi,h⟩
    exact ⟨t,j,hj,ha,hz,hp.ne'⟩

theorem perpendicular (g : Point) : ∃ u : Point, u ≠ 0 ∧ dot u g = 0 := by
  by_cases h : g.1 = 0
  · exact ⟨(1,0,0),by simp,by simp [dot,h]⟩
  · exact ⟨(-g.2.1,g.1,0),by simp [Prod.ext_iff,h],by simp [dot]; ring⟩

theorem improve_line (hx : Facet P x) (hd : Tangent P x d) (hg : 0 < dot d g) :
    ∃ i j w, Active P x i ∧ Active P x j ∧ P i ≠ P j ∧ Tangent P x w ∧
      dot w (P i) = 0 ∧ dot w (P j) = 0 ∧ 0 < dot w g := by
  obtain ⟨u,hu,hu'⟩ := perpendicular g
  obtain ⟨t,i,hv,hi,hvi,_⟩ := pivot hx hd u hu
  let v := d + t • u
  have hvg : 0 < dot v g := by rw [show v = _ from rfl,add_dot,scalar_dot,hu',mul_zero,add_zero]; exact hg
  have hn : cross g (P i) ≠ 0 := by
    intro h
    have h₁ := collinear h v
    rw [hvi,zero_smul] at h₁
    have hz := (smul_eq_zero.mp h₁.symm).resolve_left hvg.ne'
    unfold Active at hi
    simp [hz,dot] at hi
  obtain ⟨s,j,hw,hj,hwj,hne⟩ := pivot hx hv (cross g (P i)) hn
  refine ⟨i,j,_,hi,hj,?_,hw,?_,hwj,?_⟩
  · intro he
    exact hne (by rw [← he,orth_right])
  · rw [add_dot,hvi,scalar_dot,orth_right,mul_zero,add_zero]
  · rw [add_dot,scalar_dot,orth_left,mul_zero,add_zero]
    exact hvg

omit [Fintype ι] in
theorem same_ray (hx : Facet P x) {i j : ι} (hi : Active P x i) (hj : Active P x j)
    (hn : P i ≠ P j) (hd : Tangent P x d) (hdi : dot d (P i) = 0)
    (hdj : dot d (P j) = 0) (hdn : d ≠ 0)
    (hy : Feasible P y) (hyx : y ≠ x) (hyi : Active P y i) (hyj : Active P y j) :
    ∃ t : ℝ, 0 < t ∧ y-x = t • d := by
  have h := null_line (x := x) (y := y-x) hi hj hn hdi hdj
    (by rw [sub_dot,hyi,hi,sub_self]) (by rw [sub_dot,hyj,hj,sub_self])
  obtain ⟨k,hk,hne⟩ := separating hx hdn
  have hk' := lt_of_le_of_ne (hd k hk) hne
  have he := collinear h (P k)
  rw [pairing_comm (P k),pairing_comm (P k)] at he
  have hh : dot (y-x) (P k) ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact hyx (sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left hne))
  have hl := lt_of_le_of_ne (tangent_sub hy k hk) hh
  refine ⟨dot (y-x) (P k)/dot d (P k),div_pos_of_neg_of_neg hl hk',?_⟩
  apply smul_right_injective Point hne
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ hne,he]

theorem expose (P : ι → Point) {y : Point} (hy : Facet P y) :
    ∃ g, ∀ x, Feasible P x → x ≠ y → dot x g < dot y g := by
  classical
  let S := Finset.univ.filter (Active P y)
  refine ⟨∑ i ∈ S, P i,fun x hx hn => ?_⟩
  have sum_dot (w : Point) (s : Finset ι) :
      dot w (∑ i ∈ s, P i) = ∑ i ∈ s, dot w (P i) := by
    induction s using Finset.induction_on with
    | empty => simp [dot]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih,pairing_comm,add_dot,
        pairing_comm (P i),pairing_comm (∑ j ∈ s, P j)]
  rw [sum_dot,sum_dot]
  refine Finset.sum_lt_sum (fun i hi => ?_) ?_
  · rw [(Finset.mem_filter.mp hi).2]
    exact hx i
  · obtain ⟨i,hi,h⟩ := separating hy (sub_ne_zero.mpr hn)
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
    rw [sub_dot,hi] at h
    rw [hi]
    exact lt_of_le_of_ne (hx i) (sub_ne_zero.mp h)

/-- Every target facet is reached when the finite list contains the
neighbour across each genuine side. No dual-graph hypothesis is needed. -/
theorem complete {L : Finset Point} (hL : L.Nonempty) (hf : ∀ x ∈ L, Facet P x)
    (hc : ∀ x ∈ L, ∀ i j, Side P x i j →
      ∃ y ∈ L, y ≠ x ∧ Active P y i ∧ Active P y j)
    (hy : Facet P y) : y ∈ L := by
  obtain ⟨w,hw⟩ := expose P hy
  obtain ⟨z,hz,hm⟩ := L.exists_max_image (fun u => dot u w) hL
  by_contra h
  have hn : z ≠ y := by rintro rfl; exact h hz
  have hd : 0 < dot (y-z) w := by rw [sub_dot]; exact sub_pos.mpr (hw z (hf z hz).valid hn)
  obtain ⟨i,j,v,hi,hj,hn',hv,hvi,hvj,hg⟩ :=
    improve_line (hf z hz) (tangent_sub hy.valid) hd
  have hp : v ≠ 0 := by intro he; simp [he,dot] at hg
  obtain ⟨u,hu,huz,hui,huj⟩ := hc z hz i j ⟨hi,hj,hn',v,hp,hv,hvi,hvj⟩
  obtain ⟨t,ht,he⟩ :=
    same_ray (hf z hz) hi hj hn' hv hvi hvj hp (hf u hu).valid huz hui huj
  have hgt : 0 < dot (u-z) w := by rw [he,scalar_dot]; exact mul_pos ht hg
  rw [sub_dot] at hgt
  exact (not_lt_of_ge (hm u hu)) (sub_pos.mp hgt)

/-- An interior origin implies this positive-direction test.
It ensures a finite far endpoint for each dual edge. -/
def Surrounds (P : ι → Point) := ∀ u, u ≠ 0 → ∃ i, 0 < dot u (P i)

omit [Fintype ι] in
theorem two_incident (hx : Facet P x) {y z : Point} (hy : Facet P y) (hz : Facet P z)
    (hyx : y ≠ x) (hzx : z ≠ x) {i j : ι}
    (hi : Active P x i) (hj : Active P x j) (hn : P i ≠ P j)
    (hyi : Active P y i) (hyj : Active P y j)
    (hzi : Active P z i) (hzj : Active P z j) : y = z := by
  obtain ⟨t,ht,he⟩ := same_ray hx hi hj hn (tangent_sub hy.valid)
    (by rw [sub_dot,hyi,hi,sub_self]) (by rw [sub_dot,hyj,hj,sub_self])
    (sub_ne_zero.mpr hyx) hz.valid hzx hzi hzj
  have hh (k : ι) : dot z (P k)-dot x (P k) = t*(dot y (P k)-dot x (P k)) := by
    rw [← sub_dot,← sub_dot,he,scalar_dot]
  rcases le_total t 1 with h|h
  · apply sub_eq_zero.mp
    apply hz.span
    intro k hk
    rw [sub_dot,hk]
    have he' := hh k
    rw [hk] at he'
    nlinarith [mul_le_mul_of_nonneg_left (hy.valid k) ht.le,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hx.valid k))]
  · apply sub_eq_zero.mp
    apply hy.span
    intro k hk
    rw [sub_dot,hk]
    have he' := hh k
    rw [hk] at he'
    nlinarith [hz.valid k,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hx.valid k))]

theorem neighbour (hp : Surrounds P) (hx : Facet P x) {i j : ι} (hs : Side P x i j) :
    ∃ y, Facet P y ∧ y ≠ x ∧ Active P y i ∧ Active P y j := by
  classical
  obtain ⟨hi,hj,hn,d,hd,ht,hdi,hdj⟩ := hs
  let S := Finset.univ.filter (fun k => 0 < dot d (P k))
  have hS : S.Nonempty := by
    obtain ⟨k,hk⟩ := hp d hd
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let ratio (k : ι) := (1-dot x (P k)) / dot d (P k)
  obtain ⟨k,hk,hm⟩ := S.exists_min_image ratio hS
  have hk' := (Finset.mem_filter.mp hk).2
  have ha : 0 < ratio k := div_pos
    (sub_pos.mpr (lt_of_le_of_ne (hx.valid k) (fun h => (not_le.mpr hk') (ht k h)))) hk'
  let z := x + ratio k • d
  have hz : Feasible P z := by
    intro m
    unfold z
    rw [add_dot,scalar_dot]
    by_cases h : 0 < dot d (P m)
    · have h' := (le_div_iff₀ h).mp (hm m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      linarith
    · linarith [hx.valid m,mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp h)]
  have hzi : Active P z i := by
    unfold Active z
    rw [add_dot,scalar_dot,hdi,mul_zero,add_zero,hi]
  have hzj : Active P z j := by
    unfold Active z
    rw [add_dot,scalar_dot,hdj,mul_zero,add_zero,hj]
  have hzk : Active P z k := by
    unfold Active z ratio
    rw [add_dot,scalar_dot,div_mul_cancel₀ _ hk'.ne']
    ring
  refine ⟨z,⟨hz,?_⟩,?_,hzi,hzj⟩
  · intro w hw
    have he := collinear (null_line (x := x) hi hj hn hdi hdj (hw i hzi) (hw j hzj)) (P k)
    rw [pairing_comm (P k),pairing_comm (P k),hw k hzk,zero_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hk'.ne'
  · intro he
    rw [he] at hzk
    exact not_le.mpr hk' (ht k hzk)

theorem connected (hp : Surrounds P) (hx : Facet P x) (hy : Facet P y) :
    Relation.ReflTransGen (Adjacent P) x y := by
  classical
  let face (z : {z // Facet P z}) := Finset.univ.filter (Active P z.val)
  have hinj : Function.Injective face := by
    intro u v he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply u.property.span
    intro i hi
    have hm : i ∈ face u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [he] at hm
    rw [sub_dot,hi,(Finset.mem_filter.mp hm).2,sub_self]
  let _ := Fintype.ofInjective face hinj
  let reach := Relation.ReflTransGen (Adjacent P) x
  let L := (Finset.univ.filter (fun z : {z // Facet P z} => reach z.val)).image Subtype.val
  have mem (z : Point) : z ∈ L ↔ Facet P z ∧ reach z := by
    simp only [L,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,hr,rfl⟩
      exact ⟨v.property,hr⟩
    · rintro ⟨hz,hr⟩
      exact ⟨⟨z,hz⟩,hr,rfl⟩
  apply ((mem y).mp ?_).2
  apply complete (L := L) ⟨x,(mem _).mpr ⟨hx,.refl⟩⟩ (fun z hz => ((mem z).mp hz).1) _ hy
  intro z hz i j hs
  obtain ⟨hz',hr⟩ := (mem z).mp hz
  obtain ⟨w,hw,hn,hi,hj⟩ := neighbour hp hz' hs
  have ha : Adjacent P z w := ⟨hz',hw,hn.symm,i,j,hs.1,hs.2.1,hs.2.2.1,hi,hj⟩
  exact ⟨w,(mem w).mpr ⟨hw,hr.tail ha⟩,hn,hi,hj⟩

omit [Fintype ι] in
theorem adjacent_side (h : Adjacent P x y) :
    ∃ i j, Side P x i j ∧ Side P y i j := by
  obtain ⟨hx,hy,hn,i,j,hi,hj,hd,hi',hj'⟩ := h
  exact ⟨i,j,⟨hi,hj,hd,y-x,sub_ne_zero.mpr hn.symm,tangent_sub hy.valid,
    by rw [sub_dot,hi',hi,sub_self],by rw [sub_dot,hj',hj,sub_self]⟩,
    ⟨hi',hj',hd,x-y,sub_ne_zero.mpr hn,tangent_sub hx.valid,
    by rw [sub_dot,hi',hi,sub_self],by rw [sub_dot,hj',hj,sub_self]⟩⟩

theorem ridge_closure {L : Finset Point} (hL : L.Nonempty) (hf : ∀ x ∈ L, Facet P x)
    (hc : ∀ x ∈ L, ∀ i j, Side P x i j → ∃ y ∈ L, ∃ z ∈ L,
      y ≠ z ∧ Active P y i ∧ Active P y j ∧ Active P z i ∧ Active P z j) :
    ∀ x, x ∈ L ↔ Facet P x := by
  refine fun x => ⟨hf x,fun hx => complete hL hf ?_ hx⟩
  intro v hv i j hs
  obtain ⟨y,hy,z,hz,hn,hi,hj,hi',hj'⟩ := hc v hv i j hs
  by_cases h : y = v
  · exact ⟨z,hz,h ▸ hn.symm,hi',hj'⟩
  · exact ⟨y,hy,h,hi,hj⟩

end TriOctagon.RidgeClosure
