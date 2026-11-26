module
public meta import Lean
import all InventoryChallenge

/-! The shared mathematical finite sum is an explicit abstraction boundary.
Its arguments are still inspected: only arithmetic partition/selection domains
are permitted, and a graph count or other choice oracle in a weight is rejected.
This does not claim that Mathlib's noncomputable notation is executable code. -/
open Lean Meta Elab Command

meta def auditInventoryData : MetaM (Nat × Nat) := do
  let env ← getEnv
  let mut pending := [`ReducibleFlow.Statement.inventoryTable,
    `ReducibleFlow.Statement.inventoryNumerator,
    `ReducibleFlow.Statement.inventoryEndpointNumerator]
  let mut visited : Std.HashSet Name := {}
  let sums ← IO.mkRef (0 : Nat)
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if visited.contains name then continue
    visited := visited.insert name
    if name == `Classical.choice || name == `Nat.card ||
      name == `ReducibleFlow.Statement.cycleFixedStrong ||
      name.toString.startsWith "ReducibleFlow.Formal.numericEquivariant" ||
      name == `ReducibleFlow.Formal.numericFixedHeaderTable then
      throwError "Graph-count/choice oracle outside standard finite-sum notation: {name}"
    if name == `ReducibleFlow.Statement.populationSum then continue
    if let some (.defnInfo definition) := env.find? name then
      let children ← IO.mkRef (#[] : Array Name)
      let _ ← Meta.transform definition.value (pre := fun expression => do
        if ← isProof expression then return .done expression
        if expression.getAppFn.constName? == some `ReducibleFlow.Statement.populationSum then
          let args := expression.getAppArgs
          if args.size ≥ 1 then
            let domain := args[0]!
            let head := domain.getAppFn.constName?
            unless head == some `ReducibleFlow.Formal.CyclePartition ||
              head == some `ReducibleFlow.Formal.NumericCycleSelectionVector do
              throwError "Non-arithmetic or unreviewed finite-sum domain in {name}: {domain}"
            sums.modify (·+1)
        if let .const child _ := expression then children.modify (·.push child)
        return .continue)
      pending := (← children.get).toList ++ pending
  return (visited.size, ← sums.get)

elab "#audit_inventory" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == `InventoryChallenge do continue
      if let .defnInfo definition := info then
        if ← isProof definition.value then continue
        let _ ← Meta.transform definition.value (pre := fun expression => do
          if ← isProof expression then return .done expression
          if expression.isSorry then throwError "Unconstrained computational hole: {name}"
          return .continue)
        definitions := definitions.push name.toString
    let (dataConstants, sums) ← auditInventoryData
    return Json.mkObj [("no_computational_holes", Json.bool true),
      ("no_graph_count_oracles_in_arithmetic_closure", Json.bool true),
      ("standard_finite_sum_domains_are_arithmetic", Json.bool true),
      ("new_executable_algorithm_claim", Json.bool false),
      ("algorithm_data_constants_checked", toJson dataConstants),
      ("arithmetic_sum_occurrences_checked", toJson sums),
      ("checked_definitions", toJson definitions)]
  IO.FS.writeFile "inventory_data_audit.json" result.pretty
  logInfo "PASS: explicit finite-sum recurrence, no data holes or graph-count oracles."

#audit_inventory
