module
public meta import Lean
public meta section
open Lean Meta Elab Command
elab "#reject_false_type_certificate" : command => do
  liftTermElabM do
    let wanted ← mkEq (mkConst ``Nat) (mkConst ``Bool)
    let wrong ← mkEqRefl (mkConst ``Nat)
    let declaration : Declaration := .thmDecl {
      name := `referee_bad_type_certificate
      levelParams := []
      type := wanted
      value := wrong
    }
    addDecl declaration (forceExpose := true)
#reject_false_type_certificate
