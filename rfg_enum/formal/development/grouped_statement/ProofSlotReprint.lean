module
public meta import Lean

/-! Source-generation diagnostic, not a mathematical theorem or Comparator.
Only kernel-typed proof subterms may become proof slots. Every expression
replacement must remain definitionally equal to the original value; no data
subterm, predicate body or declaration type is erased. Final candidates still
require independent elaboration, a data-hole audit and the official checks. -/
public meta section
open Lean Meta Elab Command

def proofSlotValue (value : Expr) : MetaM (Expr × Nat × Nat) := do
  let erased ← IO.mkRef 0
  let projected ← IO.mkRef 0
  let result ← Meta.transform value (pre := fun expression => do
    if ← isProof expression then
      erased.modify (· + 1)
      return .done (← mkSorry (← inferType expression) true)
    if let some reduced ← reduceProjOf? expression
        (fun name => name.toString.startsWith "ReducibleFlow.") then
      projected.modify (· + 1)
      return .visit reduced
    if let some reduced ← reduceProj? expression then
      projected.modify (· + 1)
      return .visit reduced
    return .continue)
  unless ← isDefEq value result do
    throwError "Proof-slot transformation changed a computed value"
  unless ← isDefEq (← inferType value) (← inferType result) do
    throwError "Proof-slot transformation changed a value's type"
  return (result, ← erased.get, ← projected.get)

elab "#reprint_proof_slots " "[" names:ident,* "]" " to " file:str : command => do
  let report ← liftTermElabM do
    let mut rows : Array Json := #[]
    let mut rejected : Array Json := #[]
    for name in names.getElems.map Syntax.getId do
      let info ← getConstInfo name
      let .defnInfo definition := info | continue
      if ← isProof definition.value then continue
      let (value, erased, projected) ← proofSlotValue definition.value
      if erased == 0 && projected == 0 then continue
      let dependencies ← IO.mkRef ({} : Std.HashSet Name)
      let remember (expression : Expr) : CoreM Unit := do
        match expression with
        | .const name _ => dependencies.modify (·.insert name)
        | .proj name _ _ => dependencies.modify (·.insert name)
        | _ => pure ()
      let _ ← Core.transform definition.type (pre := fun expression => do
        remember expression
        return .continue)
      let _ ← Meta.transform value (pre := fun expression => do
        if ← isProof expression then return .done expression
        remember expression
        return .continue)
      let pretty (expression : Expr) (typedBinders : Bool) := withOptions (fun options =>
        options.setBool `pp.proofs true |>.setBool `pp.universes false
          |>.setBool `pp.fullNames false |>.setBool `pp.funBinderTypes typedBinders
          |>.setBool `pp.coercions false
          |>.setBool `pp.structureInstances true) do
        pure ((← ppExpr expression).pretty 100)
      -- Types are elaborated before bodies, so subtype/quantifier domain
      -- annotations must be explicit even when body lambda types infer.
      let typeText ← pretty info.type true
      let valueText ← pretty value true
      let saved ← Term.saveState
      let accepted ← try
        let parsedTerm ← match Parser.runParserCategory (← getEnv) `term valueText with
          | .ok parsed => pure parsed
          | .error message => throwError "Reprinted {name} does not parse: {message}"
        let reconstructed ← Term.elabTerm parsedTerm (some definition.type)
        Term.synthesizeSyntheticMVarsNoPostponing
        let reconstructed ← instantiateMVars reconstructed
        if reconstructed.hasExprMVar then
          throwError "Reprinted {name} contains an unresolved metavariable"
        unless ← isDefEq reconstructed definition.value do
          throwError "Reprinted {name} does not reconstruct its original computed value"
        pure true
      catch _ => pure false
      saved.restore true
      if !accepted then
        rejected := rejected.push (Json.mkObj [("name", toJson name.toString),
          ("source_rewrite_accepted", Json.bool false),
          ("original_definition_retained", Json.bool true)])
        continue
      rows := rows.push (Json.mkObj [
        ("name", toJson name.toString),
        ("universe_parameters", toJson (info.levelParams.map Name.toString)),
        ("type", toJson typeText), ("value", toJson valueText),
        ("proof_subterms_replaced", toJson erased),
        ("record_projections_reduced", toJson projected),
        ("transformed_type_and_nonproof_dependencies", toJson ((← dependencies.get).toArray.map Name.toString)),
        ("reprinted_body_reelaborated_definitionally_equal", Json.bool true),
        ("native_value_definitionally_equal", Json.bool true),
        ("native_value_type_definitionally_equal", Json.bool true)])
    return Json.mkObj [("declarations", Json.arr rows),
      ("rejected_source_reprints", Json.arr rejected),
      ("nonproof_subterms_erased", Json.bool false),
      ("record_projections_definitionally_reduced", Json.bool true),
      ("official_comparator_pass", Json.bool false),
      ("proof_or_comparator_result", Json.bool false)]
  IO.FS.writeFile file.getString report.pretty
  logInfo "Proof-only slots reprinted; native values and types are definitionally unchanged."
