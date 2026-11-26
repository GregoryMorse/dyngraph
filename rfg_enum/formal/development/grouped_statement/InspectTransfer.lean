module
public meta import Lean
import all TransferPackages

open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 4096

meta def profileStatementNames (expression : Expr) : MetaM (Array Name) := do
  let names ← IO.mkRef ({} : Std.HashSet Name)
  let _ ← Core.transform expression (pre := fun e => do
    match e with
    | .const name _ => names.modify (·.insert name)
    | .proj name _ _ => names.modify (·.insert name)
    | _ => pure ()
    return .continue)
  return (← names.get).toArray

elab "#inspect_profile_statement" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let roots := #[`ReducibleFlow.Statement.rotation_partition_injective,
      `ReducibleFlow.Statement.rotation_configuration_count,
      `ReducibleFlow.Statement.rotation_configuration_no_header,
      `ReducibleFlow.Statement.rotation_configuration_fixed_header,
      `ReducibleFlow.Statement.rotation_return_period,
      `ReducibleFlow.Statement.compiled_endpoint_numerator_exact,
      `ReducibleFlow.Statement.compiled_endpoint_orbit_count,
      `ReducibleFlow.Statement.compiled_cycle_orbit_count,
      `ReducibleFlow.Statement.compiled_cycle_numerator_divisible,
      `ReducibleFlow.Statement.compiled_cycle_table_fixed,
      `ReducibleFlow.Statement.compiled_cycle_table_unique,
      `ReducibleFlow.Statement.compiled_cycle_table_header]
    let mut queue := roots.toList
    let mut seen : Std.HashSet Name := {}
    let mut rows : Array Json := #[]
    while !queue.isEmpty do
      let name := queue.head!
      queue := queue.tail!
      if seen.contains name then continue
      seen := seen.insert name
      unless name.toString.startsWith "ReducibleFlow." do continue
      let some info := env.find? name | throwError "Missing profile declaration {name}"
      let typed ← profileStatementNames info.type
      let mut dependencies := typed
      let mut kind := "other"
      match info with
      | .defnInfo definition =>
          kind := "definition"
          dependencies := dependencies ++ (← profileStatementNames definition.value)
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
  IO.FS.writeFile "transfer_statement_dependencies.json" result.pretty
  logInfo "Profile statement dependency report written; no publication gate asserted."

#inspect_profile_statement
