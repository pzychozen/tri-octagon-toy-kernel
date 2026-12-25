module

public import TriOctagon.PassiveContract
public import TriOctagon.Lens

/-! HISTORY §5.1. Compare a pre-update recorder with a direct initial-plus-
updated sampler. Time advances by repeated application of a supplied tick. -/
@[expose] public section
noncomputable section
namespace TriOctagon.HistoryRows
open Historical Readouts

inductive Mode | staged | ema
abbrev Vector := ℝ × ℝ × ℝ
abbrev Cache := ℝ × Vector × Vector × Vector

structure Frame where
  x : Tri
  q : ℕ
  t : ℝ
  m : ℝ
  cache : Cache

def bearing (q : ℕ) := 2 * Real.pi * ↑(q%12) / 12
def remember : Mode → ℝ → Tri → ℝ
  | .staged, _, _ => 0
  | .ema, m, x => Lens.advance m x

def inspect (mode : Mode) (x : Tri) (q : ℕ) (t m : ℝ) : Cache :=
  let θ := bearing q
  let z := match mode with
    | .staged => Lens.staged x 0.618 0.244 θ 0.577 t
    | .ema => Lens.committed x 0.618 0.244 θ m
  let macroVec : Vector := (z*Real.cos θ,z*Real.sin θ,z)
  let chiral : Vector := (cA x,cB x,cC x)
  (z,macroVec,chiral,macroVec + (1/2:ℝ) • chiral)

def start (x : Tri) : Frame := ⟨x,0,0,0,0⟩
def commit (a : Profile) (mode : Mode) (tick : ℝ → ℝ) (s : Frame) : Frame :=
  let y := polar (wells a) s.x
  let q := (s.q+1)%12
  let t := tick s.t
  let m := remember mode s.m y
  ⟨y,q,t,m,inspect mode y q t m⟩

def raw (a : Profile) (x : Tri) (n : ℕ) :=
  (Native.step (1/20) (1/5) (1/1000) (wells a))^[n] x
def history (a : Profile) (x : Tri) (n : ℕ) : Mode → ℝ
  | .staged => 0
  | .ema => Lens.memory (fun j => raw a x (j+1)) 0 n

def sample (a : Profile) (x : Tri) (mode : Mode) (tick : ℝ → ℝ) (refresh : Bool) (n : ℕ) : Frame :=
  let y := raw a x n
  let m := history a x n mode
  let q := n%12
  let t := tick^[n] 0
  ⟨y,q,t,m,if n = 0 ∧ refresh = false then 0 else inspect mode y q t m⟩

variable (a : Profile) (x : Tri) (mode : Mode) (tick : ℝ → ℝ)

theorem read_new (n : ℕ) :
    history a x (n+1) mode = remember mode (history a x n mode) (raw a x (n+1)) := by
  cases mode <;> rfl

theorem matched (n : ℕ) :
    (commit a mode tick)^[n] (start x) = sample a x mode tick false n := by
  induction n with
  | zero => cases mode <;> rfl
  | succ n ih =>
    have e : polar (wells a) (raw a x n) = raw a x (n+1) := by
      rw [Historical.matched]; exact (Function.iterate_succ_apply' _ _ _).symm
    have h : (n%12+1)%12 = (n+1)%12 := by omega
    rw [Function.iterate_succ_apply',ih]
    simp only [commit,sample,e,h,read_new,Function.iterate_succ_apply',Nat.succ_ne_zero,
      false_and,ite_false]

def archive (n : ℕ) :=
  let run := fun i => (commit a mode tick)^[i] (start x)
  ((List.range n).map run,run n)

def samples (refresh : Bool) (n : ℕ) :=
  (List.range (n+1)).map (sample a x mode tick refresh)

theorem with_terminal (n : ℕ) :
    (archive a x mode tick n).1 ++ [(archive a x mode tick n).2] =
      samples a x mode tick false n := by
  simp [archive,samples,List.range_succ,matched]

theorem initial_only (n : ℕ) :
    sample a x mode tick true (n+1) = sample a x mode tick false (n+1) := by
  simp [sample]

theorem refresh_iff (n : ℕ) :
    samples a x mode tick true n = samples a x mode tick false n ↔
      inspect mode x 0 0 0 = 0 := by
  have e (k : ℕ) : List.range (k+1) = 0 :: (List.range k).map Nat.succ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      conv_rhs => rw [List.range_succ,List.map_append]
      rw [List.range_succ,ih]
      rfl
  unfold samples
  rw [e]
  have h : (sample a x mode tick true ∘ Nat.succ) = (sample a x mode tick false ∘ Nat.succ) :=
    funext (initial_only a x mode tick)
  rw [List.map_cons,List.map_cons,List.map_map,List.map_map,h,List.cons.injEq]
  cases mode <;> simp [sample,raw,history,Lens.memory,Frame.mk.injEq]

theorem nonzero_cache (h : (cA x,cB x,cC x) ≠ (0 : Vector)) (n : ℕ) :
    samples a x mode tick true n ≠ samples a x mode tick false n := by
  intro he
  exact h (congrArg (fun u : Cache => u.2.2.1) ((refresh_iff a x mode tick n).mp he))

end TriOctagon.HistoryRows
