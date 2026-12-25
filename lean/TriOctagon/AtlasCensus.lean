module

public import Mathlib.Data.List.Nodup

/-! Frozen K0 census. The independent extraction check compares each tuple with
the source crosswalk. No scientific statement is inferred from a row label. -/
@[expose] public section
namespace TriOctagon.AtlasCensus

inductive Class where
  | core | optional | historical | research | unresolved
  deriving BEq, DecidableEq
inductive Kind where
  | direct | embedded | boundary | paper | software | literal | byDefinition | missing
  deriving BEq, DecidableEq
inductive Depth where
  | full | sufficient | na
  deriving BEq, DecidableEq

abbrev Id := String × ℕ

structure Row where
  key : Id
  bucket : Class
  kind : Kind
  depth : Depth

def rows : List Row := [
  ⟨("A", 1), .core, .embedded, .sufficient⟩,
  ⟨("A", 2), .core, .direct, .full⟩,
  ⟨("A", 3), .core, .embedded, .sufficient⟩,
  ⟨("A", 4), .core, .direct, .sufficient⟩,
  ⟨("A", 5), .core, .embedded, .full⟩,
  ⟨("A", 6), .core, .direct, .full⟩,
  ⟨("A", 7), .core, .direct, .full⟩,
  ⟨("A", 8), .core, .direct, .full⟩,
  ⟨("A", 9), .core, .direct, .full⟩,
  ⟨("N", 1), .core, .software, .na⟩,
  ⟨("B", 1), .core, .direct, .full⟩,
  ⟨("B", 2), .optional, .direct, .full⟩,
  ⟨("B", 3), .optional, .direct, .full⟩,
  ⟨("B", 4), .optional, .direct, .full⟩,
  ⟨("B", 5), .core, .direct, .full⟩,
  ⟨("B", 6), .optional, .software, .na⟩,
  ⟨("C", 1), .core, .direct, .full⟩,
  ⟨("C", 2), .core, .direct, .full⟩,
  ⟨("C", 3), .core, .direct, .full⟩,
  ⟨("C", 4), .core, .direct, .full⟩,
  ⟨("C", 5), .core, .direct, .full⟩,
  ⟨("C", 6), .core, .direct, .full⟩,
  ⟨("C", 7), .core, .direct, .full⟩,
  ⟨("D", 1), .optional, .direct, .full⟩,
  ⟨("D", 2), .optional, .direct, .full⟩,
  ⟨("D", 3), .optional, .direct, .full⟩,
  ⟨("D", 4), .optional, .direct, .full⟩,
  ⟨("D", 5), .optional, .direct, .full⟩,
  ⟨("D", 6), .optional, .direct, .full⟩,
  ⟨("D", 7), .optional, .direct, .full⟩,
  ⟨("D", 8), .optional, .direct, .full⟩,
  ⟨("E", 1), .optional, .direct, .full⟩,
  ⟨("E", 2), .optional, .direct, .full⟩,
  ⟨("E", 3), .optional, .direct, .full⟩,
  ⟨("E", 4), .optional, .direct, .full⟩,
  ⟨("E", 5), .historical, .software, .na⟩,
  ⟨("E", 6), .optional, .direct, .full⟩,
  ⟨("E", 7), .optional, .direct, .full⟩,
  ⟨("E", 8), .historical, .direct, .full⟩,
  ⟨("E", 9), .optional, .direct, .full⟩,
  ⟨("E", 10), .optional, .direct, .full⟩,
  ⟨("E", 11), .optional, .direct, .full⟩,
  ⟨("E", 12), .optional, .direct, .full⟩,
  ⟨("E", 13), .research, .paper, .sufficient⟩,
  ⟨("E", 14), .research, .boundary, .sufficient⟩,
  ⟨("F", 1), .research, .embedded, .sufficient⟩,
  ⟨("F", 2), .research, .direct, .full⟩,
  ⟨("F", 3), .research, .direct, .full⟩,
  ⟨("F", 4), .research, .direct, .full⟩,
  ⟨("F", 5), .research, .direct, .full⟩,
  ⟨("F", 6), .research, .direct, .full⟩,
  ⟨("F", 7), .research, .boundary, .sufficient⟩,
  ⟨("X", 1), .optional, .direct, .full⟩,
  ⟨("X", 2), .optional, .direct, .full⟩,
  ⟨("X", 3), .optional, .direct, .full⟩,
  ⟨("X", 4), .optional, .direct, .full⟩,
  ⟨("X", 5), .optional, .direct, .full⟩,
  ⟨("L", 1), .historical, .literal, .na⟩,
  ⟨("L", 2), .historical, .literal, .na⟩,
  ⟨("L", 3), .historical, .literal, .na⟩,
  ⟨("L", 4), .historical, .literal, .na⟩,
  ⟨("L", 5), .historical, .literal, .na⟩,
  ⟨("L", 6), .historical, .literal, .na⟩,
  ⟨("R", 1), .research, .boundary, .sufficient⟩,
  ⟨("R", 2), .research, .boundary, .sufficient⟩,
  ⟨("R", 3), .research, .boundary, .sufficient⟩,
  ⟨("R", 4), .research, .paper, .sufficient⟩,
  ⟨("S", 1), .core, .software, .na⟩,
  ⟨("S", 2), .core, .software, .na⟩,
  ⟨("S", 3), .core, .software, .na⟩,
  ⟨("S", 4), .core, .software, .na⟩,
  ⟨("S", 5), .core, .software, .na⟩,
  ⟨("O", 1), .unresolved, .byDefinition, .na⟩,
  ⟨("O", 2), .unresolved, .byDefinition, .na⟩,
  ⟨("O", 3), .unresolved, .byDefinition, .na⟩]

def declared : List Id :=
  [("A",9), ("N",1), ("B",6), ("C",7), ("D",8), ("E",14), ("F",7), ("X",5),
   ("L",6), ("R",4), ("S",5), ("O",3)].flatMap fun p =>
      (List.range p.2).map fun i => (p.1,i+1)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem census : rows.length = 75 ∧ rows.map Row.key = declared := by decide +kernel

theorem once : (rows.map Row.key).Nodup := by decide +kernel

theorem classes :
    ([Class.core, .optional, .historical, .research, .unresolved].map
      fun c => (rows.filter fun r => r.bucket == c).length) =
      [24,27,8,13,3] := by decide +kernel

theorem dispositions :
    ([Kind.direct, .embedded, .boundary, .paper, .software, .literal, .byDefinition, .missing].map
      fun k => (rows.filter fun r => r.kind == k).length) =
      [47,4,5,2,8,6,3,0] := by decide +kernel

theorem unresolved :
    (rows.filter fun r => r.bucket == .unresolved).map Row.key =
      [("O",1),("O",2),("O",3)] ∧
    ∀ r ∈ rows, (r.kind = .byDefinition ↔ r.bucket = .unresolved) ∧ r.kind ≠ .missing := by
  decide +kernel

/-- Rows with a stated mathematical owner versus three separate reasons
    a row does not have an applicable reconstruction depth. -/
theorem depth :
    ([Depth.full, .sufficient, .na].map
      fun k => (rows.filter fun r => r.depth == k).length) = [47,11,17] ∧
    ∀ r ∈ rows, (r.depth = .na ↔ r.kind = .software ∨ r.kind = .literal ∨
      r.kind = .byDefinition) := by decide +kernel

end TriOctagon.AtlasCensus
