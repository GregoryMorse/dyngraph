module
public meta import Lean
import all TransferChallenge

open Lean Elab Command Meta
meta def auditProfileAlgorithm : MetaM Nat := do
  let env ← getEnv
  let mut pending := [`ReducibleFlow.Statement.compiledCycleNumerator,
    `ReducibleFlow.Statement.compiledEndpointNumerator,
    `ReducibleFlow.Statement.rotationRegionReturn,`ReducibleFlow.Statement.rotationStep]
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if visited.contains name then continue
    visited := visited.insert name
    if name == `Classical.choice || name == `Nat.card ||
      name == `ReducibleFlow.Statement.cycleFixedStrong ||
      name.toString.startsWith "ReducibleFlow.Formal.numericEquivariant" ||
      name == `ReducibleFlow.Formal.numericFixedHeaderTable then
      throwError "Counting oracle/noncomputable choice in evaluator data closure: {name}"
    if let some (.defnInfo definition) := env.find? name then
      let children ← IO.mkRef (#[] : Array Name)
      let _ ← Meta.transform definition.value (pre := fun expression => do
        if ← isProof expression then return .done expression
        if let .const child _ := expression then children.modify (·.push child)
        return .continue)
      pending := (← children.get).toList ++ pending
  return visited.size

elab "#audit_profile" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    let mut theorems : Array String := #[]
    for (name,info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == `TransferChallenge do continue
      if let .thmInfo _ := info then
        theorems := theorems.push name.toString
      if let .defnInfo definition := info then
        if ← isProof definition.value then continue
        let _ ← Meta.transform definition.value (pre := fun expression => do
          if ← isProof expression then return .done expression
          if expression.isSorry then throwError "Unconstrained computational hole: {name}"
          return .continue)
        definitions := definitions.push name.toString
    let algorithmCount ← auditProfileAlgorithm
    return Json.mkObj [("no_computational_holes",Json.bool true),
      ("algorithm_no_count_or_choice_oracles",Json.bool true),
      ("algorithm_data_constants_checked",toJson algorithmCount),
      ("checked_definitions",toJson definitions),("theorems",toJson theorems)]
  IO.FS.writeFile "transfer_data_hole_audit.json" result.pretty
  logInfo "PASS: no computational holes in the independent profile statement."

#audit_profile
