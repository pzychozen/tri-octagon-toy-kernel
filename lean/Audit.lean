import Lean
import TriOctagon

/- Check transitive axiom dependencies in the elaborated environment, including
private helpers reachable through public proofs. No theorem count is hard-coded. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut names : Array String := #[]
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`TriOctagon).isPrefixOf modName do continue
    if let .axiomInfo _ := ci then throwError "project axiom {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {name}"
    if ci.isTheorem && (`TriOctagon).isPrefixOf name && !name.isInternal then
      names := names.push s!"{modName} {name}"
  if names.isEmpty then throwError "no project theorems"
  for entry in names.qsort (· < ·) do
    IO.println s!"checked {entry}"
  IO.println s!"Audited {names.size} exported theorem declarations including generated auxiliaries."
