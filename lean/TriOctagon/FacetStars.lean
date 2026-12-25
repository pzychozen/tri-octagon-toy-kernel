module

public import TriOctagon.RidgeClosure

/-! A pair of already supported faces meeting a candidate at each vertex
certifies all true neighbours. No cyclic-order oracle is needed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FacetStars
open Shell RidgeClosure
variable {ι : Type*} {P : ι → Point} {x y z : Point} {i j k : ι}

structure Corner (P : ι → Point) (x y z : Point) (i j k : ι) : Prop where
  fy : Feasible P y
  fz : Feasible P z
  xi : Active P x i
  xj : Active P x j
  xk : Active P x k
  yi : Active P y i
  yj : Active P y j
  yk : dot y (P k) < 1
  zi : Active P z i
  zj : dot z (P j) < 1
  zk : Active P z k

theorem span_triple (h : Corner P x y z i j k) (d : Point)
    (hi : dot d (P i) = 0) (hj : dot d (P j) = 0) (hk : dot d (P k) = 0) : d = 0 := by
  have ne : P i ≠ P j := fun e => h.zj.ne (e ▸ h.zi)
  have hh := null_line (x:=x) (y:=y-x) h.xi h.xj ne hi hj
    (by rw [sub_dot,h.yi,h.xi,sub_self]) (by rw [sub_dot,h.yj,h.xj,sub_self])
  have he := collinear hh (P k)
  rw [pairing_comm (P k),pairing_comm (P k),sub_dot,h.xk,hk,zero_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.yk.ne)

theorem actual (h : Corner P x y z i j k) (hx : Feasible P x) : Facet P x :=
  ⟨hx,fun d hd => span_triple h d (hd _ h.xi) (hd _ h.xj) (hd _ h.xk)⟩

theorem covered (h : Corner P x y z i j k) {m : ι} (hs : Side P x i m) :
    Active P y m ∨ Active P z m := by
  obtain ⟨_,hm,_,d,hd,ht,hi,hdm⟩ := hs
  by_contra! he
  have hmy : dot (y-x) (P m) < 0 := by
    rw [sub_dot,hm]; exact sub_neg.mpr (lt_of_le_of_ne (h.fy m) he.1)
  have hmz : dot (z-x) (P m) < 0 := by
    rw [sub_dot,hm]; exact sub_neg.mpr (lt_of_le_of_ne (h.fz m) he.2)
  let a := dot d (P k) / dot (y-x) (P k)
  let b := dot d (P j) / dot (z-x) (P j)
  have hy : dot (y-x) (P k) < 0 := by rw [sub_dot,h.xk]; exact sub_neg.mpr h.yk
  have hz : dot (z-x) (P j) < 0 := by rw [sub_dot,h.xj]; exact sub_neg.mpr h.zj
  have ha : 0 ≤ a := div_nonneg_of_nonpos (ht _ h.xk) hy.le
  have hb : 0 ≤ b := div_nonneg_of_nonpos (ht _ h.xj) hz.le
  have hh : d = a • (y-x) + b • (z-x) := by
    apply sub_eq_zero.mp
    apply span_triple h
    · rw [sub_dot,add_dot,scalar_dot,scalar_dot,hi,sub_dot,sub_dot,h.xi,h.yi,h.zi]
      ring
    · rw [sub_dot,add_dot,scalar_dot,scalar_dot,sub_dot y x,h.yj,h.xj,sub_self,mul_zero,zero_add]
      unfold b
      rw [div_mul_cancel₀ _ hz.ne,sub_self]
    · rw [sub_dot,add_dot,scalar_dot,scalar_dot,sub_dot z x,h.zk,h.xk,sub_self,mul_zero,add_zero]
      unfold a
      rw [div_mul_cancel₀ _ hy.ne,sub_self]
  rw [hh,add_dot,scalar_dot,scalar_dot] at hdm
  have ha' : a = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hb hmz.le]
  have hb' : b = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hmy.le]
  exact hd (by rw [hh,ha',hb',zero_smul,zero_smul,add_zero])

/-- Entries are exact zero sets in the given finite generator array. -/
abbrev Face := List ℕ
abbrev Census := List Face

variable {n : ℕ} {M : Census} {f : Face} {Q : Fin n → Point}

def agrees (Q : Fin n → Point) (f : Face) (x : Point) :=
  ∀ i, Active Q x i ↔ i.val ∈ f

def Supported (Q : Fin n → Point) (M : Census) :=
  ∀ f ∈ M, ∃ x, Feasible Q x ∧ agrees Q f x

def Link (M : Census) (n : ℕ) (f : Face) (i : ℕ) :=
  ∃ y ∈ M, i ∈ y ∧ ∃ z ∈ M, i ∈ z ∧
    (∃ j ∈ f, j < n ∧ j ∈ y ∧ j ∉ z) ∧ (∃ k ∈ f, k < n ∧ k ∈ z ∧ k ∉ y)

def Closed (n : ℕ) (M : Census) := M ≠ [] ∧
  ∀ f ∈ M, (∃ i ∈ f, i < n) ∧ ∀ i ∈ f, Link M n f i

def corners (M : Census) (n : ℕ) (f : Face) (i : ℕ) :=
  M.any fun y => y.contains i && M.any fun z => z.contains i &&
    (f.any fun j => decide (j < n) && y.contains j && !(z.contains j)) &&
    (f.any fun k => decide (k < n) && z.contains k && !(y.contains k))

def closed (n : ℕ) (M : Census) :=
  !M.isEmpty && M.all fun f => (f.any fun i => decide (i < n)) && f.all (corners M n f)

theorem closed_sound (h : closed n M = true) : Closed n M := by
  simp [closed,corners,and_assoc] at h


  simpa only [Closed, Link, and_assoc] using h

theorem corners_exist (h : Supported Q M) (hc : Closed n M) (hf : f ∈ M)
    (hfx : agrees Q f x) (i : Fin n) (hi : i.val ∈ f) :
    ∃ y z j k u v, u ∈ M ∧ v ∈ M ∧ agrees Q u y ∧ agrees Q v z ∧ Corner Q x y z i j k := by
  obtain ⟨u,hu,hui,v,hv,hvi,⟨j,hj,hjn,hju,hjv⟩,⟨k,hk,hkn,hkv,hku⟩⟩ :=
    (hc.2 _ hf).2 _ hi
  obtain ⟨y,hy,hy'⟩ := h u hu
  obtain ⟨z,hz,hz'⟩ := h v hv
  let p : Fin n := ⟨j,hjn⟩
  let q : Fin n := ⟨k,hkn⟩
  exact ⟨y,z,p,q,u,v,hu,hv,hy',hz',hy,hz,(hfx i).mpr hi,(hfx p).mpr hj,(hfx q).mpr hk,
    (hy' i).mpr hui,(hy' p).mpr hju,lt_of_le_of_ne (hy q) (fun eq => hku ((hy' q).mp eq)),
    (hz' i).mpr hvi,lt_of_le_of_ne (hz p) (fun eq => hjv ((hz' p).mp eq)),(hz' q).mpr hkv⟩

theorem complete (h : Supported Q M) (hc : Closed n M) (x : Point) :
    Facet Q x ↔ Feasible Q x ∧ ∃ f ∈ M, agrees Q f x := by
  classical
  let F := {f // f ∈ M}
  let _ : Fintype F := Fintype.ofList (M.attach) (fun _ => List.mem_attach _ _)
  choose point hp using (fun f : F => h f.val f.property)
  let L := Finset.univ.image point
  have ne : L.Nonempty := by
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil M hc.1
    exact ⟨point ⟨f,hf⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have he (z : Point) (hz : z ∈ L) : Feasible Q z ∧ ∃ f ∈ M, agrees Q f z := by
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hp f).1,f.val,f.property,(hp f).2⟩
  have fa (z : Point) (hz : Feasible Q z ∧ ∃ f ∈ M, agrees Q f z) : Facet Q z := by
    obtain ⟨hz,f,hf,hfz⟩ := hz
    obtain ⟨i,hi,hin⟩ := (hc.2 _ hf).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hc'⟩ := corners_exist h hc hf hfz ⟨i,hin⟩ hi
    exact actual hc' hz
  refine ⟨fun hx => he x (RidgeClosure.complete ne (fun z hz => fa z (he z hz)) ?_ hx),fa x⟩
  intro z hz i j hs
  obtain ⟨_,f,hf,hfz⟩ := he z hz

  obtain ⟨a,b,u,v,s,t,hs',ht',ha,hb,hco⟩ :=
    corners_exist h hc hf hfz i ((hfz i).mp hs.1)
  have belongs (w : Point) (g : Face) (hg : g ∈ M) (hw : Feasible Q w)
      (hwg : agrees Q g w) : w ∈ L := by
    let r : F := ⟨g,hg⟩
    have hf' := fa w ⟨hw,g,hg,hwg⟩
    have eq : point r = w := by
      apply sub_eq_zero.mp
      apply hf'.span
      intro k hkw
      rw [sub_dot,hkw,((hp r).2 k).mpr ((hwg k).mp hkw),sub_self]
    exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,eq⟩
  rcases covered hco hs with hj|hj
  · refine ⟨a,belongs a s hs' hco.fy ha,?_,hco.yi,hj⟩
    intro hw
    exact hco.yk.ne (hw ▸ hco.xk)
  · refine ⟨b,belongs b t ht' hco.fz hb,?_,hco.zi,hj⟩
    intro hw
    exact hco.zj.ne (hw ▸ hco.xj)

end TriOctagon.FacetStars
