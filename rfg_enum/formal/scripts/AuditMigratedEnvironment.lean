module
public meta import Lean
public import Solution

open Lean Elab Command

/- Audit every actual declaration in the migrated mathematical environment,
including private/generated auxiliaries. The frozen legacy selector list is
retained for historical reconciliation, not silently renamed or substituted.
Every substantive theorem named by the original 74-row ledger must be present.
This does not modify or certify the independent Challenge. -/
elab "#audit_migrated_environment" : command => do
  let manifestText ← IO.FS.readFile "PORT_MANIFEST.json"
  let manifest ← ofExcept (Json.parse manifestText)
  let hashes ← ofExcept (manifest.getObjVal? "generated_sha256")
  let fields ← ofExcept hashes.getObj?
  let mut modules : Std.HashSet String := {}
  for (filename, _) in fields.toArray do
    if filename.endsWith ".lean" then
      modules := modules.insert (filename.dropEnd 5).toString
  modules := modules.insert "Solution"
  let expected : Array String ← ofExcept (manifest.getObjValAs? (Array String) "original_public_audit_names")
  let semantic : Array String ← ofExcept (manifest.getObjValAs? (Array String) "semantic_proof_names")
  let env ← getEnv
  let mut observed : Std.HashSet String := {}
  let mut rows : Array Json := #[]
  let mut unexpected : Array Json := #[]
  for (name, _) in env.constants do
    let some index := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[index.toNat]!.toString
    if !modules.contains owner then continue
    observed := observed.insert name.toString
    let axioms ← liftCoreM (collectAxioms name)
    let axiomNames := axioms.map Name.toString
    let row := Json.mkObj [("name", toJson name.toString), ("module", toJson owner),
      ("axioms", toJson axiomNames)]
    rows := rows.push row
    if axiomNames.any (fun axiomName => !["propext", "Quot.sound", "Classical.choice"].contains axiomName) then
      unexpected := unexpected.push row
  let missing := expected.filter (fun name => !observed.contains name)
  let semanticMissing := semantic.filter (fun name => !observed.contains name)
  let result := Json.mkObj [("audited_actual_declarations", toJson rows.size),
    ("original_public_names", toJson expected.size), ("original_names_not_present", toJson missing),
    ("semantic_proof_names", toJson semantic.size), ("semantic_proof_names_missing", toJson semanticMissing),
    ("unexpected_axiom_declarations", toJson unexpected), ("declarations", toJson rows),
    ("official_Comparator_or_CI_pass", Json.bool false)]
  IO.FS.writeFile ".lake/publication-port/actual-environment-axioms.json" result.pretty
  unless unexpected.isEmpty do
    throwError "Migrated environment has unexpected axioms; see the recorded complete inventory"
  unless semanticMissing.isEmpty do
    throwError "A substantive theorem from the original statement ledger is absent"
  logInfo m!"Audited {rows.size} actual declarations; {missing.size} legacy names require explicit reconciliation."

#audit_migrated_environment
