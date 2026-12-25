module

public import TriOctagon.OuterLines

/-! Incidence changes at the six event patches. Label lists are sorted
sets, not polygon traversal orders. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterTransition
open Shell RidgeClosure FacetStars OuterInventory OuterData OuterEnvelope OuterLines
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def removed (a b : Census) := a.filter (fun f => !(b.contains f))
def stable := facesC1.filter (fun f => facesC2.contains f)
def changed (M : Census) := removed M stable
def insertLabel (i : ℕ) : Face → Face
  | [] => [i]
  | j::s => if i ≤ j then i::j::s else j::insertLabel i s
def transform (r : ℕ → ℕ) (f : Face) := (f.map r).foldr insertLabel []

def image (f : Face) : Census :=
  let g := transform rot f
  let h := transform rot g
  [f,g,h,transform flip f,transform flip g,transform flip h]

def representative : Face := [8,16,19,31,32,40]
def before : Census := [[8,16,31,32],[8,19,32],[16,31,40]]
def after : Census := [[8,19,31,40],[16,19,32,40]]

theorem patches : stable.length = 38 ∧ stable.all (fun f => facesT.contains f) ∧
    (changed facesC1).length = 18 ∧ (changed facesT).length = 6 ∧
    (changed facesC2).length = 12 ∧
    (image representative).Nodup ∧
    ((image representative).all fun f => (changed facesT).contains f) ∧
    (before.flatMap image).Nodup ∧
    ((before.flatMap image).all fun f => (changed facesC1).contains f) ∧
    (after.flatMap image).Nodup ∧
    ((after.flatMap image).all fun f => (changed facesC2).contains f) := by
  decide +kernel

def inside (M : Census) (f : Face) := M.filter fun g => g.all fun i => f.contains i
def regroup (f : Face) :=
  let l := inside facesC1 f
  let r := inside facesC2 f
  l.length == 3 && (l.countP (fun g => g.length == 3) == 2) &&
    (l.countP (fun g => g.length == 4) == 1) &&
    r.length == 2 && (r.all fun g => g.length == 4) &&
    f.all (fun i => l.any (fun g => g.contains i) && r.any (fun g => g.contains i))

theorem regrouping : (changed facesT).all regroup := by decide +kernel

abbrev Pair := ℕ × ℕ
def edges (M : Census) : List Pair :=
  (M.flatMap fun f => f.flatMap fun i =>
    (f.filter fun j => decide (i<j) &&
      M.any (fun g => !(g == f) && g.contains i && g.contains j)).map fun j => (i,j)).eraseDups

theorem pair_iff {M : Census} {i j : ℕ} :
    (i,j) ∈ edges M ↔
      ∃ f ∈ M, i ∈ f ∧ j ∈ f ∧ i < j ∧
        ∃ g ∈ M, g ≠ f ∧ i ∈ g ∧ j ∈ g := by
  simp [edges,and_assoc]

def geometric {n : ℕ} (P : Fin n → Point) (i j : Fin n) :=
  i.val < j.val ∧ ∃ x y, Facet P x ∧ Facet P y ∧ x ≠ y ∧
    Active P x i ∧ Active P x j ∧ Active P y i ∧ Active P y j

theorem edge_iff {n : ℕ} {P : Fin n → Point} {M : Census} (h : Inventory P M) (i j : Fin n) :
    (i.val,j.val) ∈ edges M ↔ geometric P i j := by
  rw [pair_iff]
  constructor
  · rintro ⟨f,hf,hi,hj,hij,g,hg,hn,hgi,hgj⟩
    obtain ⟨x,hx,ha⟩ := h.represented f hf
    obtain ⟨y,hy,hb⟩ := h.represented g hg
    refine ⟨hij,x,y,hx,hy,?_,(ha i).mpr hi,(ha j).mpr hj,(hb i).mpr hgi,(hb j).mpr hgj⟩
    rintro rfl
    obtain ⟨k,hk,hk'⟩ := (h.data.unique _ hg _ hf).resolve_left hn
    let m : Fin n := ⟨k,(h.data.good _ hg).2.1 _ hk⟩
    exact hk' ((ha m).mp ((hb m).mpr hk))
  · rintro ⟨hij,x,y,hx,hy,hn,hxi,hxj,hyi,hyj⟩
    obtain ⟨_,f,hf,ha⟩ := (h.complete _).mp hx
    obtain ⟨_,g,hg,hb⟩ := (h.complete _).mp hy
    refine ⟨f,hf,(ha i).mp hxi,(ha j).mp hxj,hij,g,hg,?_,(hb i).mp hyi,(hb j).mp hyj⟩
    rintro rfl
    apply hn
    apply sub_eq_zero.mp
    apply hx.span
    intro k hk
    rw [sub_dot,hk,(hb k).mpr ((ha k).mp hk),sub_self]

def lost := (edges facesC1).filter fun e => !(edges facesT).contains e
def gained := (edges facesC2).filter fun e => !(edges facesT).contains e

theorem edge_counts :
    (edges facesA).length = 48 ∧ (edges facesC1).length = 96 ∧
    (edges facesT).length = 84 ∧ (edges facesC2).length = 90 ∧
    (edges facesB).length = 36 := by decide +kernel

theorem event_intersection :
    ((edges facesT).all (fun e => (edges facesC1).contains e && (edges facesC2).contains e)) ∧
    ((edges facesC1).all (fun e => !(edges facesC2).contains e || (edges facesT).contains e)) ∧
    lost.length = 12 ∧ gained.length = 6 ∧
    (8,32) ∈ lost ∧ (16,31) ∈ lost ∧ (19,40) ∈ gained := by decide +kernel

theorem edge_intersection (e : Pair) :
    e ∈ edges facesT ↔ e ∈ edges facesC1 ∧ e ∈ edges facesC2 := by
  obtain ⟨h₁,h₂,_⟩ := event_intersection
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    Bool.not_eq_true'] at h₁ h₂
  refine ⟨h₁ e,fun h => ?_⟩
  exact (h₂ e h.1).resolve_left (by simp [h.2])

theorem fold_equation (x : ℝ) (i : Fin 42) :
    let p := field x i
    field x ⟨rot i.val,(action i).1⟩ =
      ((-p.1 - Real.sqrt 3*p.2.1)/2,(Real.sqrt 3*p.1-p.2.1)/2,p.2.2) ∧
    field x ⟨flip i.val,(action i).2.1⟩ = (p.1,p.2.1,-p.2.2) := by
  have hr : label ⟨rot i.val,(action i).1⟩ = ((label i).1+1,(label i).2) := (action i).2.2.1
  have hf : label ⟨flip i.val,(action i).2.1⟩ =
      ((label i).1,(label i).2.1,!(label i).2.2) := (action i).2.2.2
  dsimp only
  rw [coordinate,coordinate,coordinate,hr,hf]
  obtain ⟨j,k,b⟩ := label i
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  let w := Meetings.abscissa (2*x) k
  have hm := congrArg (fun r => r*w) hs
  dsimp only [w] at hm
  fin_cases j <;> cases b <;>
    norm_num [Meetings.position,Meetings.chart,axis,panel,Meetings.sign,Fin.add_def,
      Prod.ext_iff] <;> repeat' first | constructor | ring1 | linarith only [hs,hm]

theorem surrounds {x : ℝ} (hx : 0 < x) : Surrounds (field x) := by
  intro v hv
  by_contra! h
  have hh (p : Shell.Panel) (b : Bool) :
      dot v (Meetings.chart p 1 (Meetings.sign b * (2*x)) - axis) ≤ 0 := by
    obtain ⟨i,hi⟩ := bijective.2 (p,0,b)
    have he := h i
    rw [coordinate,hi] at he
    simpa [Meetings.position,Meetings.height,Meetings.kind,Meetings.abscissa,
      Meetings.sign,Meetings.magnitude,Meetings.positive] using he
  have hz (b : Bool) : v.2.2 * (Meetings.sign b*x) ≤ 0 := by
    have h₀ := hh 0 b
    have h₁ := hh 1 b
    have h₂ := hh 2 b
    norm_num [dot,Meetings.chart,panel,axis] at h₀ h₁ h₂
    linarith
  have hvz : v.2.2 = 0 := by
    have hp := hz true
    have hn := hz false
    norm_num [Meetings.sign] at hp hn
    exact (mul_eq_zero.mp (by linarith : v.2.2*x = 0)).resolve_right hx.ne'
  have h₀ := hh 0 true
  have h₁ := hh 1 true
  have h₂ := hh 2 true
  norm_num [dot,Meetings.chart,panel,axis,hvz] at h₀ h₁ h₂
  have hy : v.2.1 = 0 :=
    (mul_eq_zero.mp (by linarith : v.2.1*Real.sqrt 3 = 0)).resolve_right (by positivity)
  exact hv (Prod.ext (by dsimp; linarith) (Prod.ext hy hvz))

theorem normalize {x d : ℝ} (hx : 0 < x) {v : Point} (hv : v ≠ 0)
    (hs : ∀ i, dot v (field x i) ≤ d) :
    0 < d ∧ Feasible (field x) (d⁻¹ • v) ∧
      ∀ i, Active (field x) (d⁻¹ • v) i ↔ dot v (field x i) = d := by
  obtain ⟨i,hi⟩ := surrounds hx v hv
  have hd := lt_of_lt_of_le hi (hs i)
  refine ⟨hd,fun j => ?_,fun j => ?_⟩
  · rw [scalar_dot,inv_mul_eq_div,div_le_iff₀ hd,one_mul]; exact hs j
  · rw [Active,scalar_dot,inv_mul_eq_div,div_eq_iff hd.ne',one_mul]

end TriOctagon.OuterTransition
