module
public meta import Lean

/-! Kernel-expression audit of a generated independent statement. Proof holes
are allowed only in proposition-valued expressions, never in computed data. -/
public meta section
open Lean Meta Elab Command

elab "#audit_independent " target:ident " to " file:str : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    let mut propositions : Array String := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == target.getId do continue
      match info with
      | .defnInfo definition =>
        if ← isProof definition.value then
          propositions := propositions.push name.toString
          continue
        let _ ← Meta.transform definition.value (pre := fun expression => do
          if ← isProof expression then return .done expression
          if expression.isSorry then throwError "Computational hole in {name}"
          return .continue)
        definitions := definitions.push name.toString
      | .thmInfo _ => propositions := propositions.push name.toString
      | .axiomInfo _ | .opaqueInfo _ =>
        unless ← isProp info.type do throwError "Nonpropositional opaque declaration {name}"
        propositions := propositions.push name.toString
      | _ => pure ()
    return Json.mkObj [("module", toJson target.getId.toString),
      ("no_computational_holes", Json.bool true),
      ("checked_definitions", toJson definitions), ("propositions", toJson propositions)]
  IO.FS.writeFile file.getString result.pretty
  logInfo "Independent statement contains no computational proof holes."
