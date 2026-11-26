module
public meta import Lean
import all GammaBoundaryPackages

open Lean Meta Elab Command
set_option maxHeartbeats 0

/-- Inspect statement/data dependencies and separately audit the full proof axioms. -/
elab "#inspect_gamma_physical" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let roots := #[`ReducibleFlow.Statement.gamma_physical_package,
      `ReducibleFlow.Statement.gamma_partition_word_length,
      `ReducibleFlow.Formal.mem_uniqueList,
      `ReducibleFlow.Formal.subtypeVertices_complete,
      `ReducibleFlow.Formal.same_permutation_orbit_refl,
      `ReducibleFlow.Formal.same_permutation_orbit_symm,
      `ReducibleFlow.Formal.same_permutation_orbit_trans,
      `ReducibleFlow.Statement.gamma_choice_finite,
      `ReducibleFlow.Statement.finiteSomewhereGraphs,
      `ReducibleFlow.Statement.finitePartitions,
      `ReducibleFlow.Statement.gamma_unit_census,
      `ReducibleFlow.Statement.gamma_empty_census,
      `ReducibleFlow.Statement.gamma_singleton_census]
    let permitted := #[`propext, `Quot.sound, `Classical.choice]
    let mut axioms : Array Json := #[]
    for name in roots do
      let found ← Lean.collectAxioms name
      for axiomName in found do
        unless permitted.contains axiomName do
          throwError "Prohibited axiom {axiomName} in {name}"
      axioms := axioms.push (Json.mkObj [("name", toJson name.toString),
        ("axioms", toJson (found.map Name.toString))])
    let mut queue := roots.toList
    let mut seen : Std.HashSet Name := {}
    let mut rows : Array Json := #[]
    while !queue.isEmpty do
      let name := queue.head!
      queue := queue.tail!
      if seen.contains name then continue
      seen := seen.insert name
      unless name.toString.startsWith "ReducibleFlow." do continue
      let some info := env.find? name | throwError "Missing declaration {name}"
      let refs ← IO.mkRef ({} : Std.HashSet Name)
      let visit (expression : Expr) : CoreM Unit := do
        let _ ← Core.transform expression (pre := fun e => do
          match e with
          | .const n _ => refs.modify (·.insert n)
          | .proj n _ _ => refs.modify (·.insert n)
          | _ => pure ()
          return .continue)
      visit info.type
      let mut kind := "other"
      match info with
      | .defnInfo value => kind := "definition"; visit value.value
      | .thmInfo _ => kind := "theorem"
      | .inductInfo _ =>
          kind := "inductive"
          for (child, _) in env.constants do
            if child.toString.startsWith (name.toString ++ ".") then
              if let some (.ctorInfo _) := env.find? child then refs.modify (·.insert child)
      | .ctorInfo _ => kind := "constructor"
      | .recInfo _ => kind := "recursor"
      | .axiomInfo _ =>
          if name.toString.contains "._proof_" then
            unless ← isProp info.type do throwError "Nonpropositional auxiliary {name}"
            kind := "auxiliary_proof"
      | _ => pure ()
      let dependencies := (← refs.get).toArray
      queue := dependencies.toList ++ queue
      let sourceModule := match env.getModuleIdxFor? name with
        | some index => env.header.moduleNames[index.toNat]!.toString
        | none => ""
      rows := rows.push (Json.mkObj [("name", toJson name.toString), ("kind", toJson kind),
        ("source_module", toJson sourceModule),
        ("dependencies", toJson (dependencies.map Name.toString))])
    return Json.mkObj [("whole_paper_complete", Json.bool false),
      ("permitted_axioms_only", Json.bool true), ("root_axioms", Json.arr axioms),
      ("roots", toJson (roots.map Name.toString)), ("declarations", Json.arr rows)]
  IO.FS.writeFile "gamma_physical_statement_dependencies.json" result.pretty
  logInfo "Gamma physical recurrence statement dependency and proof-axiom audit passed."

#inspect_gamma_physical
