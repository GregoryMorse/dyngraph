module
public meta import Lean
import all InventoryEndpointPackages

open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 4096

meta def inventoryStatementNames (expression : Expr) : MetaM (Array Name) := do
  let names ← IO.mkRef ({} : Std.HashSet Name)
  let _ ← Core.transform expression (pre := fun e => do
    match e with
    | .const name _ => names.modify (·.insert name)
    | .proj name _ _ => names.modify (·.insert name)
    | _ => pure ()
    return .continue)
  return (← names.get).toArray

elab "#inspect_inventory_statement" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let roots := #[`ReducibleFlow.Statement.inventory_table_fixed,
      `ReducibleFlow.Statement.inventory_table_unique,
      `ReducibleFlow.Statement.inventory_table_header,
      `ReducibleFlow.Statement.inventory_orbit_count,
      `ReducibleFlow.Statement.inventory_numerator_divisible,
      `ReducibleFlow.Statement.inventory_endpoint_numerator_exact,
      `ReducibleFlow.Statement.inventory_endpoint_orbit_count,
      `ReducibleFlow.Statement.cycle_vertex_positive,
      `ReducibleFlow.Formal.rooted_iso_refl,
      `ReducibleFlow.Formal.rooted_iso_symm,
      `ReducibleFlow.Formal.rooted_iso_trans,
      `ReducibleFlow.Formal.root_exit_iso_refl,
      `ReducibleFlow.Formal.root_exit_iso_symm,
      `ReducibleFlow.Formal.root_exit_iso_trans,
      `ReducibleFlow.Formal.publication_cycle_unit_bound,
      `ReducibleFlow.Formal.publication_cycle_unit_multiplicity,
      `ReducibleFlow.Formal.publication_cycle_anchor_value,
      `ReducibleFlow.Formal.publication_cycle_sum_fields,
      `ReducibleFlow.Formal.publication_cycle_remainder_fields,
      `ReducibleFlow.Formal.publication_cycle_selected_fields,
      `ReducibleFlow.Formal.publication_cycle_quotient_fields,
      `ReducibleFlow.Formal.publication_cycle_remove_unit_fields,
      `ReducibleFlow.Formal.publication_cycle_remove_fields,
      `ReducibleFlow.Formal.publication_cycle_fin_elements,
      `ReducibleFlow.Formal.publication_inventory_partition_fields]
    let mut queue := roots.toList
    let mut seen : Std.HashSet Name := {}
    let mut rows : Array Json := #[]
    while !queue.isEmpty do
      let name := queue.head!
      queue := queue.tail!
      if seen.contains name then continue
      seen := seen.insert name
      unless name.toString.startsWith "ReducibleFlow." do continue
      let some info := env.find? name | throwError "Missing inventory declaration {name}"
      let typed ← inventoryStatementNames info.type
      let mut dependencies := typed
      let mut kind := "other"
      match info with
      | .defnInfo definition =>
          kind := "definition"
          dependencies := dependencies ++ (← inventoryStatementNames definition.value)
      | .thmInfo _ => kind := "theorem"
      | .inductInfo _ =>
          kind := "inductive"
          for (child,_) in env.constants do
            if child.toString.startsWith (name.toString++".") then
              if let some (.ctorInfo _) := env.find? child then dependencies := dependencies.push child
      | .ctorInfo _ => kind := "constructor"
      | .recInfo _ => kind := "recursor"
      | _ => pure ()
      queue := dependencies.toList ++ queue
      let sourceModule := match env.getModuleIdxFor? name with
        | some index => env.header.moduleNames[index.toNat]!.toString
        | none => ""
      rows := rows.push (Json.mkObj [("name",toJson name.toString),("kind",toJson kind),
        ("source_module",toJson sourceModule),
        ("dependencies",toJson (dependencies.map Name.toString))])
    return Json.mkObj [("diagnostic_only",Json.bool true),
      ("roots",toJson (roots.map Name.toString)),("declarations",toJson rows)]
  IO.FS.writeFile "inventory_statement_dependencies.json" result.pretty
  logInfo "Inventory statement dependency report written; no publication gate asserted."

#inspect_inventory_statement
