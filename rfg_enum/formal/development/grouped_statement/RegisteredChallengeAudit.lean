module
public meta import Lean

/-! Independent-statement data audit for explicitly registered unique ports.
Only a complete named implementation value may be left open. Every other
non-proof expression is checked by the same strict rule as the literal audit.
The separate typed native audit proves each port's complete unique meaning. -/
public meta section
open Lean Meta Elab Command

elab "#audit_registered " target:ident " using " "[" ports:ident,* "]"
    " to " file:str : command => do
  let registered := ports.getElems.map Syntax.getId
  unless registered.toList.Nodup do throwError "Duplicate registered port"
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    let mut propositions : Array String := #[]
    let mut seen : Array Name := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == target.getId do continue
      match info with
      | .defnInfo definition =>
        if ← isProof definition.value then
          propositions := propositions.push name.toString
          continue
        if registered.contains name then
          lambdaTelescope definition.value fun _ body => do
            unless body.isSorry do
              throwError "Registered port must be one complete value hole: {name}"
          seen := seen.push name
        else
          let _ ← Meta.transform definition.value (pre := fun expression => do
            if ← isProof expression then return .done expression
            if expression.isSorry then throwError "Unregistered computational hole in {name}"
            return .continue)
          definitions := definitions.push name.toString
      | .thmInfo _ => propositions := propositions.push name.toString
      | .axiomInfo _ | .opaqueInfo _ =>
        unless ← isProp info.type do throwError "Nonpropositional opaque declaration {name}"
        propositions := propositions.push name.toString
      | _ => pure ()
    unless seen.size == registered.size && registered.all seen.contains do
      throwError "Registered ports do not match the Challenge's complete data holes"
    return Json.mkObj [
      ("module", toJson target.getId.toString),
      ("no_unregistered_computational_holes", Json.bool true),
      ("registered_complete_value_holes", toJson (seen.map Name.toString)),
      ("checked_definitions", toJson definitions),
      ("propositions", toJson propositions),
      ("official_comparator_pass", Json.bool false)]
  IO.FS.writeFile file.getString result.pretty
  logInfo "Exact registered data ports and every remaining computed body checked."
