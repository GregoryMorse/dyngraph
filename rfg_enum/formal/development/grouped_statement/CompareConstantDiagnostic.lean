module
public meta import Lean

/-! Exact current constant metadata diagnostic; not a comparison waiver. -/
public meta section
open Lean Meta Elab Command

private def definitionDiagnostic (definition : DefinitionVal) : Json :=
  let hints := match definition.hints with
    | .opaque => "opaque"
    | .abbrev => "abbrev"
    | .regular height => "regular:" ++ toString height
  Json.mkObj [
    ("name", toJson definition.name.toString),
    ("levels", toJson (definition.levelParams.map Name.toString)),
    ("type", toJson (toString definition.type)),
    ("value", toJson (toString definition.value)),
    ("hints", toJson hints),
    ("safety", toJson (reprStr definition.safety))]

elab "#constant_diagnostic " name:ident " to " file:str : command => do
  let info ← getConstInfo name.getId
  let .defnInfo definition := info | throwError "Expected an actual definition"
  let output := definitionDiagnostic definition
  IO.FS.writeFile file.getString output.pretty

elab "#definition_diagnostics" "[" names:ident,* "]" "to" file:str : command => do
  let mut rows : Array Json := #[]
  for name in names.getElems do
    match (← getEnv).find? name.getId with
    | some (.defnInfo definition) => rows := rows.push (definitionDiagnostic definition)
    | none => rows := rows.push (Json.mkObj [("name", toJson name.getId.toString),
        ("absent", toJson true)])
    | _ => pure ()
  IO.FS.writeFile file.getString (Json.arr rows).pretty
