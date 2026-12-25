module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Induction
public import TriOctagon.CellBounds
public import Mathlib.Tactic.NormNum

/-! Temporal encoding, one-eighth-period lag. Clip at each event.
true denotes LQ. The mean code cannot enter the directional decision. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Saturation

abbrev Block := ℤ × ℤ
abbrev State := Block × Block
def clip (x : ℤ) := max (-2048) (min 2047 x)
def event (p : Block) (a b : ℤ) : Block := (clip (p.1+a),clip (p.2+b))

/-- LQ uses A on the plus block, B on the minus block. UQ exchanges these. -/
def A (p : Block) := event (event p 167 (-193)) 255 18
def B (p : Block) := event (event p 167 193) (-18) (-255)
def update (s : State) (label : Bool) : State :=
  if label then (A s.1,B s.2) else (B s.1,A s.2)

def valid (p : Block) := -2048 ≤ p.1 ∧ p.1 ≤ 2047 ∧ -2048 ≤ p.2 ∧ p.2 ≤ 2047
def reached (n : ℕ) (p : Block) :=
  valid p ∧ min 2029 (-2048+149*(n:ℤ)) ≤ p.1 ∧ p.2 ≤ max (-2030) (2047-62*(n:ℤ))

theorem paired {p : Block} (hp : valid p) :
    A p = (min 2047 (p.1+422),max (-2030) (p.2-175)) ∧
    B p = (min 2029 (p.1+149),max (-2048) (min 1792 (p.2-62))) := by
  simp only [A,B,event,clip,Prod.mk.injEq]
  unfold valid at hp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega

theorem progress {p : Block} {n : ℕ} (hp : reached n p) :
    reached (n+1) (A p) ∧ reached (n+1) (B p) := by
  rw [(paired hp.1).1,(paired hp.1).2]
  simp only [reached,valid] at *
  constructor <;> repeat' apply And.intro
  all_goals omega

theorem all_labels (labels : List Bool) {s : State} (hs : valid s.1 ∧ valid s.2) :
    reached labels.length (labels.foldl update s).1 ∧
    reached labels.length (labels.foldl update s).2 := by
  induction labels using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil,List.foldl_nil,reached,valid] at *
    constructor <;> repeat' apply And.intro
    all_goals omega
  | append_singleton l b ih =>
    obtain ⟨h₁,h₂⟩ := progress ih.1
    obtain ⟨h₃,h₄⟩ := progress ih.2
    rw [List.foldl_append,List.length_append]
    cases b
    · exact ⟨h₂,h₃⟩
    · exact ⟨h₁,h₄⟩

theorem terminal {p : Block} {n : ℕ} (hn : 66 ≤ n) (h : reached n p) :
    A p = (2047,-2030) ∧ B p = (2029,-2048) := by
  rw [(paired h.1).1,(paired h.1).2]
  simp only [reached,valid,Prod.mk.injEq] at *
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega

def signature (label : Bool) : State :=
  if label then ((2047,-2030),(2029,-2048)) else ((2029,-2048),(2047,-2030))

theorem after_67 {prior : List Bool} (h : 66 ≤ prior.length)
    {s : State} (hs : valid s.1 ∧ valid s.2) (last : Bool) :
    (prior ++ [last]).foldl update s = signature last := by
  obtain ⟨a,b⟩ := all_labels prior hs
  obtain ⟨ha,hb⟩ := terminal h a
  obtain ⟨hc,hd⟩ := terminal h b
  cases last <;> simp [List.foldl_append,update,signature,ha,hb,hc,hd]

def power (p : Block) : ℝ := ((p.1:ℝ)^2+(p.2:ℝ)^2)/1024^2
def numerator (s : State) := power s.1-power s.2
def signal (s : State) := numerator s/(power s.1+power s.2)
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem reversal {prior : List Bool} (h : 66 ≤ prior.length)
    {s : State} (hs : valid s.1 ∧ valid s.2) (last : Bool) :
    let out := (prior ++ [last]).foldl update s
    sign last * numerator out = -9/262144 ∧ sign last * signal out < 0 := by
  rw [after_67 h hs last]
  cases last <;> norm_num [sign,signal,numerator,power,signature]

/-! New bound for the same event-wise rule. The upper cap 1792 on the
imaginary coordinate in block B cannot be discarded for a sharp threshold. -/

def sharper (n : ℕ) (p : Block) := p.2 ≤
  if n = 0 then 2047 else if n = 1 then 1872 else max (-2030) (1792 - 62*((n:ℤ)-2))

theorem sharp_step {p : Block} {n : ℕ} (hp : valid p) (h : sharper n p) :
    sharper (n+1) (A p) ∧ sharper (n+1) (B p) := by
  rw [(paired hp).1,(paired hp).2]
  simp only [sharper] at *
  split_ifs at * <;> omega

theorem sharp_history (labels : List Bool) {s : State} (hs : valid s.1 ∧ valid s.2) :
    sharper labels.length (labels.foldl update s).1 ∧
    sharper labels.length (labels.foldl update s).2 := by
  induction labels using List.reverseRecOn with
  | nil => exact ⟨hs.1.2.2.2,hs.2.2.2.2⟩
  | append_singleton l b ih =>
    obtain ⟨hp,hq⟩ := all_labels l hs
    obtain ⟨h₁,h₂⟩ := sharp_step hp.1 ih.1
    obtain ⟨h₃,h₄⟩ := sharp_step hq.1 ih.2
    rw [List.foldl_append,List.length_append]
    cases b
    · exact ⟨h₂,h₃⟩
    · exact ⟨h₁,h₄⟩

theorem sharp_terminal {p : Block} {n : ℕ} (hn : 63 ≤ n) (h : reached n p)
    (hh : sharper n p) :
    A p = (2047,-2030) ∧ B p = (2029,-2048) := by
  rw [(paired h.1).1,(paired h.1).2]
  simp only [reached,valid,sharper,Prod.mk.injEq] at *
  split_ifs at hh <;> omega

theorem after_64 {prior : List Bool} (h : 63 ≤ prior.length)
    {s : State} (hs : valid s.1 ∧ valid s.2) (last : Bool) :
    (prior ++ [last]).foldl update s = signature last := by
  obtain ⟨a,b⟩ := all_labels prior hs
  obtain ⟨u,v⟩ := sharp_history prior hs
  obtain ⟨ha,hb⟩ := sharp_terminal h a u
  obtain ⟨hc,hd⟩ := sharp_terminal h b v
  cases last <;> simp [List.foldl_append,update,signature,ha,hb,hc,hd]

def witness : State := ((0,0),(0,2047))
def labels62 : List Bool := false :: List.replicate 61 true

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem witness_63 :
    valid witness.1 ∧ valid witness.2 ∧ labels62.length = 62 ∧
    (labels62 ++ [true]).foldl update witness = ((2047,-2030),(2029,-1990)) := by
  unfold valid
  decide

theorem correct_63 :
    0 < sign true * signal ((labels62 ++ [true]).foldl update witness) := by
  rw [witness_63.2.2.2]
  norm_num [sign,signal,numerator,power]

def AlwaysReversedFrom (n : ℕ) := ∀ (s : State), valid s.1 ∧ valid s.2 →
  ∀ (prior : List Bool) (last : Bool), n ≤ prior.length+1 →
  sign last * signal ((prior ++ [last]).foldl update s) < 0

theorem exact_threshold (n : ℕ) : AlwaysReversedFrom n ↔ 64 ≤ n := by
  constructor
  · intro hall
    by_contra hn
    have h := hall witness ⟨witness_63.1,witness_63.2.1⟩ labels62 true
      (by rw [witness_63.2.2.1]; omega)
    exact (not_lt_of_ge correct_63.le) h
  · intro hn s hs prior last hlen
    rw [after_64 (by omega : 63 ≤ prior.length) hs last]
    cases last <;> norm_num [sign,signal,numerator,power,signature]

open CellBounds

def sample (p : Block) (a b : ℝ) : Block :=
  (clip (round ((p.1 : ℝ)+a/delta)),clip (round ((p.2 : ℝ)+b/delta)))

theorem reduce_event (p : Block) {x y : ℝ} {a b : ℤ} (hx : cell x a) (hy : cell y b) :
    sample p x y = event p a b := by
  rw [sample,translated_code hx,translated_code hy,event]

theorem exact_blocks (p : Block) :
    sample (sample p c0 (-s0)) f e = A p ∧
    sample (sample p c0 s0) (-e) (-f) = B p := by
  obtain ⟨hc,hs,he,hf⟩ := strict_cells
  rw [reduce_event p hc (neg_cell hs),reduce_event _ hf he,
      reduce_event p hc hs,reduce_event _ (neg_cell he) (neg_cell hf)]
  exact ⟨rfl,rfl⟩

end TriOctagon.Saturation
