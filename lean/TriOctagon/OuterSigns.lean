module

public import TriOctagon.FacetStars

/-! Exact signs of homogeneous Bernstein coefficients in ℤ[√2]. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterSigns
open Shell RidgeClosure FacetStars

abbrev Q := ℤ × ℤ
abbrev V := Q × Q × Q
abbrev Segment := V × V
def val (a : Q) := (a.1:ℝ) + (a.2:ℝ)*Real.sqrt 2
def vec (v : V) : Point := (val v.1,val v.2.1,val v.2.2)
def plus (a b : Q) : Q := (a.1+b.1,a.2+b.2)
def minus (a b : Q) : Q := (a.1-b.1,a.2-b.2)
def times (a b : Q) : Q := (a.1*b.1+2*(a.2*b.2), a.1*b.2+a.2*b.1)
def prod (a b : V) := plus (times a.1 b.1) (plus (times a.2.1 b.2.1) (times a.2.2 b.2.2))
def zero (a : Q) := (a.1 == 0) && (a.2 == 0)
def pos (a : Q) : Bool :=
  if a.1 < 0 then decide (0 < a.2 ∧ a.1*a.1 < 2*a.2*a.2)
  else if a.2 < 0 then decide (2*a.2*a.2 < a.1*a.1)
  else !zero a

theorem zero_ok {a : Q} (h : zero a) : val a = 0 := by
  simp [zero] at h
  simp [val,h.1,h.2]

theorem pos_ok {a : Q} (h : pos a) : 0 < val a := by

  have he : ((a.2:ℝ)*Real.sqrt 2)^2 = 2 * (a.2:ℝ) * a.2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]; ring
  have hs := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  unfold val
  unfold pos at h
  split at h
  · simp only [decide_eq_true_eq] at h
    have hh : (a.1:ℝ)*a.1 < 2*a.2*a.2 := by exact_mod_cast h.2
    have hp : (0:ℝ) < a.2 := by exact_mod_cast h.1
    nlinarith [mul_pos hp hs]
  · rename_i ha
    have hn : (0:ℝ) ≤ a.1 := by exact_mod_cast le_of_not_gt ha
    split at h
    · simp only [decide_eq_true_eq] at h
      have hh : (2:ℝ)*a.2*a.2 < (a.1:ℝ)*a.1 := by exact_mod_cast h
      nlinarith
    · rename_i hb
      have hp : (0:ℝ) ≤ a.2 := by exact_mod_cast le_of_not_gt hb
      by_cases h' : a.1 = 0
      · simp [zero,h'] at h
        have hh : (a.2:ℝ) ≠ 0 := by exact_mod_cast h
        exact add_pos_of_nonneg_of_pos hn (mul_pos (lt_of_le_of_ne hp hh.symm) hs)
      · have hh : (a.1:ℝ) ≠ 0 := by exact_mod_cast h'
        exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hn hh.symm) (mul_nonneg hp hs.le)

theorem plus_val (a b : Q) : val (plus a b) = val a + val b := by
  simp [val,plus]; ring
theorem minus_val (a b : Q) : val (minus a b) = val a - val b := by
  simp [val,minus]; ring
theorem times_val (a b : Q) : val (times a b) = val a * val b := by
  simp [val,times]
  linear_combination -(a.2:ℝ)*b.2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
theorem prod_val (a b : V) : val (prod a b) = dot (vec a) (vec b) := by
  simp [prod,plus_val,times_val,vec,dot]; ring

structure Cubic where
  a : Q
  b : Q
  c : Q
  d : Q

def Cubic.eval (p : Cubic) (t : ℝ) :=
  (1-t)^3*val p.a + (1-t)^2*t*val p.b + (1-t)*t^2*val p.c + t^3*val p.d

def Cubic.vanish (p : Cubic) := zero p.a && zero p.b && zero p.c && zero p.d
def Cubic.strict (p : Cubic) :=
  (zero p.a || pos p.a) && (zero p.b || pos p.b) &&
  (zero p.c || pos p.c) && (zero p.d || pos p.d) && !p.vanish

theorem vanish_ok {p : Cubic} (h : p.vanish) (t : ℝ) : p.eval t = 0 := by
  simp only [Cubic.vanish,Bool.and_eq_true] at h
  simp [Cubic.eval,zero_ok h.1.1.1,zero_ok h.1.1.2,zero_ok h.1.2,zero_ok h.2]

theorem strict_ok {p : Cubic} (h : p.strict) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < p.eval t := by
  simp only [Cubic.strict,Cubic.vanish,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  have hp {a : Q} (h : zero a = true ∨ pos a = true) : 0 ≤ val a :=
    h.elim (fun he => (zero_ok he).ge) fun he => (pos_ok he).le
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hn⟩ := h
  have hu := sub_pos.mpr ht.2
  have hv := ht.1
  have ha' := hp ha
  have hb' := hp hb
  have hc' := hp hc
  have hd' := hp hd
  unfold Cubic.eval
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · rcases hc with hc|hc
      · rcases hd with hd|hd
        · simp [ha,hb,hc,hd] at hn
        · have := pos_ok hd; positivity
      · have := pos_ok hc; positivity
    · have := pos_ok hb; positivity
  · have := pos_ok ha; positivity

structure Plane where
  u : V
  v : V
  w : V
  offset : Cubic

def interp (p : Segment) (t : ℝ) : Point := (1-t) • vec p.1 + t • vec p.2
def normalAt (f : Plane) (t : ℝ) : Point :=
  (1-t)^2 • vec f.u + ((1-t)*t) • vec f.v + t^2 • vec f.w
def residual (f : Plane) (p : Segment) : Cubic :=
  ⟨minus f.offset.a (prod f.u p.1),
    minus f.offset.b (plus (prod f.u p.2) (prod f.v p.1)),
    minus f.offset.c (plus (prod f.v p.2) (prod f.w p.1)),
    minus f.offset.d (prod f.w p.2)⟩

theorem residual_eq (f : Plane) (p : Segment) (t : ℝ) :
    (residual f p).eval t = f.offset.eval t - dot (normalAt f t) (interp p t) := by
  simp only [Cubic.eval,residual,minus_val,plus_val,prod_val,normalAt,interp,add_dot,scalar_dot]
  have h1 (x y z : Point) : dot x (y+z) = dot x y + dot x z := by simp [dot]; ring
  have h2 (x y : Point) (s : ℝ) : dot x (s • y) = s*dot x y := by simp [dot]; ring
  simp only [h1,h2]
  ring

def checkPlane (n : ℕ) (pts : List Segment) (f : Plane) (m : Face) :=
  f.offset.strict && (List.range n).all fun i =>
    let p := residual f (pts.getD i 0)
    if m.contains i then p.vanish else p.strict

def generators (n : ℕ) (pts : List Segment) (t : ℝ) (i : Fin n) :=
  interp (pts.getD i.val 0) t

def normalized (f : Plane) (t : ℝ) := (f.offset.eval t)⁻¹ • normalAt f t

variable {n : ℕ} {pts : List Segment} {t : ℝ}

theorem plane_ok {f : Plane} {m : Face} (hc : checkPlane n pts f m)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Feasible (generators n pts t) (normalized f t) ∧ agrees (generators n pts t) m (normalized f t) := by
  simp only [checkPlane,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    List.contains_iff_mem] at hc
  have hd := strict_ok hc.1 ht
  have hi (i : Fin n) : dot (normalized f t) (generators n pts t i) ≤ 1 ∧
      (dot (normalized f t) (generators n pts t i) = 1 ↔ i.val ∈ m) := by
    have hp := hc.2 i.val i.isLt
    rw [normalized,scalar_dot,inv_mul_eq_div,div_le_iff₀ hd,div_eq_iff hd.ne',one_mul]
    unfold generators
    split at hp
    · have h := vanish_ok hp t
      rw [residual_eq] at h
      exact ⟨by linarith,iff_of_true (by linarith) (by assumption)⟩
    · have h := strict_ok hp ht
      rw [residual_eq] at h
      exact ⟨by linarith,iff_of_false (by linarith) (by assumption)⟩
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

def support (n : ℕ) (pts : List Segment) (entries : List (Plane × Face)) :=
  entries.all (fun e => checkPlane n pts e.1 e.2)

theorem support_ok {entries : List (Plane × Face)} (hc : support n pts entries)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Supported (generators n pts t) (entries.map Prod.snd) := by
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  exact ⟨_,plane_ok (List.all_eq_true.mp hc e he) ht⟩

end TriOctagon.OuterSigns
