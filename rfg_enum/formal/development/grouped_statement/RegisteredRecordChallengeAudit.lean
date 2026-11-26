module
public meta import Lean

/-! Strict data audit for uniquely characterized ports with concrete record
projections. Whole-value holes and concrete, hole-free record computations
are distinguished. Proof fields may be open; no partial computational hole
is permitted. Complete native specifications and uniqueness are audited
separately, and the unmodified official Comparator is a further gate. -/
public meta section
open Lean Meta Elab Command

elab "#audit_registered_records" target:ident "using" "[" ports:ident,* "]"
    "records" "[" records:ident,* "]" "to" file:str : command => do
  let registered := ports.getElems.map Syntax.getId
  let concrete := records.getElems.map Syntax.getId
  unless registered.toList.Nodup && concrete.toList.Nodup && concrete.all registered.contains do
    throwError "Invalid unique record-port registration"
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    let mut propositions : Array String := #[]
    let mut seen : Array Name := #[]
    let mut holes : Array String := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == target.getId do continue
      match info with
      | .defnInfo definition =>
        if ← isProof definition.value then
          propositions := propositions.push name.toString
          continue
        if registered.contains name then seen := seen.push name
        if registered.contains name && !concrete.contains name then
          lambdaTelescope definition.value fun _ body => do
            unless body.isSorry do throwError "Expected one whole-value hole: {name}"
          holes := holes.push name.toString
        else
          let _ ← Meta.transform definition.value (pre := fun expression => do
            if ← isProof expression then return .done expression
            if expression.isSorry then throwError "Partial or unregistered data hole in {name}"
            return .continue)
          definitions := definitions.push name.toString
      | .thmInfo _ => propositions := propositions.push name.toString
      | .axiomInfo _ | .opaqueInfo _ =>
        unless ← isProp info.type do throwError "Opaque computational declaration {name}"
        propositions := propositions.push name.toString
      | _ => pure ()
    unless seen.size == registered.size && registered.all seen.contains do
      throwError "Registered port missing from the independent module"
    return Json.mkObj [
      ("module", toJson target.getId.toString),
      ("no_unregistered_computational_holes", Json.bool true),
      ("registered_complete_value_holes", toJson holes),
      ("registered_concrete_records", toJson (concrete.map Name.toString)),
      ("checked_definitions", toJson definitions),
      ("propositions", toJson propositions),
      ("official_comparator_pass", Json.bool false)]
  IO.FS.writeFile file.getString result.pretty
  logInfo "Whole-value ports and concrete record projections checked separately."
