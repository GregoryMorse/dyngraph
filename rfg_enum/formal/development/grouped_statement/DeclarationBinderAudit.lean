module
public meta import Lean

/-! Native declaration-parameter receipts for a self-contained statement
renderer. The output records kernel binder order and types, not a guessed
order of section variables. This is not a proof or a replacement comparator. -/
public meta section
open Lean Meta Elab Command

private def binderFlavor : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

private partial def canonicalType (expression : Expr) : Expr :=
  expression.replace fun current => match current with
    | .forallE _ domain body flavor =>
      some (.forallE .anonymous (canonicalType domain) (canonicalType body) flavor)
    | .lam _ domain body flavor =>
      some (.lam .anonymous (canonicalType domain) (canonicalType body) flavor)
    | .letE _ type value body nondep =>
      some (.letE .anonymous (canonicalType type) (canonicalType value) (canonicalType body) nondep)
    | .mdata _ body => some (canonicalType body)
    | _ => none

elab "#audit_declaration_binders " "[" names:ident,* "]" " to " file:str : command => do
  let output ← liftTermElabM do
    let mut rows : Array Json := #[]
    for name in names.getElems.map Syntax.getId do
      let info ← getConstInfo name
      let parameters ← forallTelescope info.type fun arguments _ => do
        let mut parameters : Array Json := #[]
        for argument in arguments do
          let declaration ← argument.fvarId!.getDecl
          let type ← withOptions (fun options =>
            options.setBool `pp.fullNames true |>.setBool `pp.universes true) do
              pure (toString (← ppExpr declaration.type))
          parameters := parameters.push (Json.mkObj [
            ("name", toJson declaration.userName.toString),
            ("type", toJson type),
            ("flavor", toJson (binderFlavor declaration.binderInfo))])
        return parameters
      rows := rows.push (Json.mkObj [
        ("name", toJson name.toString),
        ("universe_parameters", toJson (info.levelParams.map Name.toString)),
        ("parameters", Json.arr parameters),
        ("canonical_type", toJson (toString (canonicalType info.type)))])
    return Json.mkObj [("declarations", Json.arr rows),
      ("proof_or_comparator_result", Json.bool false)]
  IO.FS.writeFile file.getString output.pretty
  logInfo "Native declaration binder receipts emitted."
