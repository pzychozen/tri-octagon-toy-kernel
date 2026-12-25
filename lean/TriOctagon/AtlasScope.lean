module

public import TriOctagon.AtlasReview

/-! Atlas §§3–6. Cross-tabulate the row dispositions and revision
receipts by stable key rather than relying on equal aggregate counts. -/
@[expose] public section
namespace TriOctagon.AtlasScope
open AtlasCensus AtlasReview
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

def merged := rows.zip revision
def cites (s : String) (r : Revision) := r.evidence.contains s
def supplementary (r : Revision) := cites "SUPPLEMENT_A" r || cites "SUPPLEMENT_F" r
def qualifiedSource (r : Revision) := cites "ATLAS07" r || cites "ATLAS08" r
def sourceRows (s : String) := (revision.filter (cites s)).map Revision.code
def qualifiedRows := merged.filter (fun p => qualifiedSource p.2)
def atlasKeys := ["ATLAS01","ATLAS02","ATLAS03","ATLAS04","ATLAS05",
  "ATLAS06","ATLAS07","ATLAS08","ATLAS09"]

theorem complete :
    merged.length = rows.length ∧ merged.length = revision.length ∧
    registry.length = 122 ∧ registry.Nodup ∧
    ∀ p ∈ merged, p.1.key = p.2.code ∧ p.2.evidence.Nodup ∧
      (∃ s ∈ atlasKeys, s ∈ p.2.evidence) := by decide +kernel

theorem changes_exact :
    sourceRows "SUPPLEMENT_A" = [("A",7),("A",8),("A",9)] ∧
    sourceRows "SUPPLEMENT_F" = [("F",2),("F",3),("F",4),("F",5),("F",6)] ∧
    sourceRows "SUPPLEMENT_A" ++ sourceRows "SUPPLEMENT_F" = changes ∧
    sourceRows "SUPPLEMENT_A_RESULT" = sourceRows "SUPPLEMENT_A" ∧
    sourceRows "SUPPLEMENT_F_RESULT" = sourceRows "SUPPLEMENT_F" ∧
    ∀ p ∈ merged, (supplementary p.2 = true ↔ p.2.preserved = false) ∧
      (p.2.preserved = false → p.1.kind = .direct ∧ p.1.depth = .full) := by decide +kernel

/-- Each column totals 47, but a different row is excluded in each. -/
theorem direct_vs_full :
    (rows.filter fun r => r.kind == .direct && r.depth == .full).length = 46 ∧
    (rows.filter fun r => r.kind == .direct && r.depth != .full).map Row.key = [("A",4)] ∧
    (rows.filter fun r => r.kind != .direct && r.depth == .full).map Row.key = [("A",5)] :=
  by decide +kernel

/-- A citation to the seventh or eighth entry does not classify the
equation itself as false or re-run any historical software. -/
theorem source_overlap :
    (sourceRows "ATLAS07").length = 18 ∧ (sourceRows "ATLAS08").length = 10 ∧
    ((sourceRows "ATLAS07").filter (sourceRows "ATLAS08").contains) = [("N",1)] ∧
    qualifiedRows.length = 27 ∧
    ([Depth.full,.sufficient,.na].map fun d =>
      (qualifiedRows.filter (fun p => p.1.depth == d)).length) = [13,4,10] ∧
    (qualifiedRows.filter (fun p => cites "ATLAS09" p.2)).map (fun p => p.1.key) =
      [("A",5),("N",1),("R",3),("O",1)] ∧
    ∀ p ∈ qualifiedRows, p.2.preserved = true ∧ supplementary p.2 = false :=
  by decide +kernel

/-- The frozen O rows have different support records. The policy
interpretation of those records belongs to the review. -/
theorem open_interfaces :
    (merged.filter (fun p => p.1.kind == .byDefinition)).map
      (fun p => (p.1.key,p.2.evidence)) =
      [(("O",1),["ATLAS08","ATLAS09","K0","MODULE__runner","MODULE_api","README"]),
       (("O",2),["ATLAS01","ATLAS06","ATLAS08","K0","PE","PF_LEDGER"]),
       (("O",3),["ATLAS06","GOLD","GOLD_RECEIPT","K0","K2B"])] := by decide +kernel

end TriOctagon.AtlasScope
