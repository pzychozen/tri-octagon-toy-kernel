module

public import TriOctagon.AtlasScope

/-! ATLAS-01 is a finite bookkeeping claim about the frozen records.
"Passed" below refers only to a bit in the archived receipt. -/
@[expose] public section
namespace TriOctagon.AtlasScope
open AtlasCensus AtlasReview

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def entries (k : AtlasCensus.Id) := merged.filter (fun p => p.1.key == k)
def outcomes (k : AtlasCensus.Id) :=
  (receipt.filter fun r => r.1.key == some k).map Prod.snd

def caveatKeys := caveats.map (fun c => "ATLAS" ++ c.1)

def Documented (p : Row × Revision) : Prop :=
  p.1.key = p.2.code ∧ p.1.kind ≠ .missing ∧
  (p.1.kind = .byDefinition ↔ p.1.bucket = .unresolved) ∧
  (∃ s ∈ atlasKeys, s ∈ p.2.evidence) ∧
  (∀ k ∈ p.2.evidence, k ∈ registry) ∧
  (qualifiedSource p.2 = true ↔ ∃ s ∈ caveatKeys, s ∈ p.2.evidence) ∧
  (supplementary p.2 = true ↔ p.2.preserved = false)

instance (p : Row × Revision) : Decidable (Documented p) := by
  unfold Documented
  infer_instance

theorem per_key : ∀ k ∈ declared, (entries k).length = 1 ∧ outcomes k = [true] := by
  decide +kernel

theorem status : ∀ p ∈ merged, Documented p := by decide +kernel

theorem checkpoint :
    declared.length = 75 ∧ declared.Nodup ∧ merged.length = 75 ∧
    (∀ k ∈ declared, (entries k).length = 1 ∧ outcomes k = [true]) ∧
    (∀ p ∈ merged, Documented p) ∧
    (rows.filter fun r => r.kind == .byDefinition).map Row.key = [("O",1),("O",2),("O",3)] ∧
    caveatKeys = ["ATLAS07","ATLAS08"] ∧
    (∀ e ∈ caveats, e.2 = ("PASS_WITH_RUNTIME_CAVEAT","OPEN_RUNTIME_CAVEAT",false)) ∧
    supplement = ("PASS",false) := by
  have hd := once
  rw [census.2] at hd
  refine ⟨?_,hd,complete.1.trans census.1,per_key,status,?_,?_,qualified.2.2⟩
  · rw [← census.2,List.length_map,census.1]
  · decide +kernel
  · decide +kernel

end TriOctagon.AtlasScope
