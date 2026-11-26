module
public meta import Lean
import all ExpandedChallenge

open Lean Elab Command Meta
elab "#audit_expanded" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let mut definitions : Array String := #[]
    let mut theorems : Array String := #[]
    for (name,info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]! == `ExpandedChallenge do continue
      if let .thmInfo _ := info then
        theorems := theorems.push name.toString
      if let .defnInfo definition := info then
        if ← isProof definition.value then continue
        let _ ← Meta.transform definition.value (pre := fun expression => do
          if ← isProof expression then return .done expression
          if expression.isSorry then
            throwError "Unconstrained computational hole: {name}"
          return .continue)
        definitions := definitions.push name.toString
    return Json.mkObj [
      ("no_computational_holes",Json.bool true),
      ("checked_definitions",toJson definitions),
      ("theorems",toJson theorems)]
  IO.FS.writeFile "expanded_data_hole_audit.json" result.pretty
  logInfo "PASS: no computational holes in the expanded mathematical statement."

#audit_expanded
