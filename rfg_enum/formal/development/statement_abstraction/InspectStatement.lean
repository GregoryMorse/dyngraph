module
public meta import Lean
import all ChallengePart03
import all PopulationMeasuresOnChallenge

open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 4096

/- This diagnostic does not certify the Challenge, which deliberately contains
holes. It measures dependency erasure justified solely by proof irrelevance. -/
meta def statementDependencies (expression : Expr) : MetaM (Array String) := do
  let names ← IO.mkRef ({} : Std.HashSet Name)
  let _ ← Core.transform expression (pre := fun e => do
    match e with
    | .const name _ => names.modify (·.insert name)
    | .proj name _ _ => names.modify (·.insert name)
    | _ => pure ()
    return .continue)
  return (← names.get).toArray.map Name.toString |>.qsort (· < ·)

meta def eraseStatementProofs (expression : Expr) : MetaM Expr :=
  Meta.transform expression (pre := fun e => do
    if ← isProof e then return .done (← mkSorry (← inferType e) false)
    return .continue)

meta def listingElementsType? (expression : Expr) : Option Expr :=
  if expression.getAppFn.isConstOf ``ReducibleFlow.Formal.FiniteListing.elements then
    expression.getAppArgs[0]?
  else none

/- The observation rewrite uses the proved population-measure lemmas. Unlike
proof erasure this is propositional, not definitional. This report measures
its potential only; it does not generate or certify new compared statements. -/
meta def normalizeObservations (expression : Expr) : MetaM Expr := do
  let normalized ← Meta.transform expression (post := fun e => do
    let args := e.getAppArgs
    if e.getAppFn.isConstOf ``ReducibleFlow.Formal.finiteCardinality then
      if let some A := args[0]? then
        return .done (← mkAppM ``ReducibleFlow.Formal.populationCardinality #[A])
    if e.getAppFn.isConstOf ``List.length then
      if let some xs := args.back? then
        if let some A := listingElementsType? xs then
          return .done (← mkAppM ``ReducibleFlow.Formal.populationCardinality #[A])
    if e.getAppFn.isConstOf ``List.sum || e.getAppFn.isConstOf ``List.prod then
      if let some xs := args.back? then
        if xs.getAppFn.isConstOf ``List.map then
          let mapArgs := xs.getAppArgs
          if let some ys := mapArgs[3]? then
            if let some A := listingElementsType? ys then
              if let some weight := mapArgs[2]? then
                let target ← inferType e
                if target.isConstOf ``Nat then
                  let operation := if e.getAppFn.isConstOf ``List.sum then
                    ``ReducibleFlow.Formal.populationNatSum
                    else ``ReducibleFlow.Formal.populationNatProduct
                  return .done (← mkAppM operation #[A, weight])
                if target.isConstOf ``Int && e.getAppFn.isConstOf ``List.sum then
                  return .done (← mkAppM ``ReducibleFlow.Formal.populationIntSum #[A, weight])
    return .done e)
  eraseStatementProofs normalized

elab "#test_observation_normalization" : command => do
  liftTermElabM do
    let ordinaryLength ← Term.elabTerm (← `(([1, 1] : List Nat).length)) none
    let ordinarySum ← Term.elabTerm (← `(([1, 1] : List Nat).sum)) none
    for expression in [ordinaryLength, ordinarySum] do
      unless ← isDefEq expression (← normalizeObservations expression) do
        throwError "An arbitrary, possibly repeated list was rewritten as a population"
    let observedLength ← Term.elabTerm
      (← `((ReducibleFlow.Formal.finListing 1).elements.length)) none
    let normalized ← normalizeObservations observedLength
    unless normalized.getAppFn.isConstOf ``ReducibleFlow.Formal.populationCardinality do
      throwError "A genuine finite population observation was not recognized"
    let expected ← Term.elabTerm
      (← `(ReducibleFlow.Formal.populationCardinality (Fin 1))) none
    unless ← isDefEq normalized expected do
      throwError "The counted population type changed during normalization"
  logInfo "PASS: arbitrary repeated lists retained; actual finite population type retained."

#test_observation_normalization

elab "#inspect_statement" : command => do
  let result ← liftTermElabM do
    let env ← getEnv
    let mut rows : Array Json := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[index.toNat]!.toString.startsWith "ChallengePart" do continue
      let erasedType ← eraseStatementProofs info.type
      let observedType ← normalizeObservations info.type
      unless ← isDefEq info.type erasedType do
        throwError "Proof erasure changed declaration type: {name}"
      let mut valueFields : List (String × Json) := []
      if let .defnInfo definition := info then
        let erased ← eraseStatementProofs definition.value
        unless ← isDefEq definition.value erased do
          throwError "Proof erasure changed definition: {name}"
        valueFields := [
          ("value_dependencies", toJson (← statementDependencies definition.value)),
          ("erased_value_dependencies", toJson (← statementDependencies erased)),
          ("erased_value_bytes", toJson ((← ppExpr erased).pretty.toUTF8.size)),
          ("observation_value_dependencies", toJson (← statementDependencies (← normalizeObservations definition.value)))]
      rows := rows.push (Json.mkObj ([
        ("name", toJson name.toString),
        ("kind", toJson (match info with
          | .thmInfo _ => "theorem" | .defnInfo _ => "definition"
          | .ctorInfo _ => "constructor" | .inductInfo _ => "inductive"
          | .recInfo _ => "recursor" | _ => "other")),
        ("type_dependencies", toJson (← statementDependencies info.type)),
        ("erased_type_dependencies", toJson (← statementDependencies erasedType)),
        ("observation_type_dependencies", toJson (← statementDependencies observedType)),
        ("erased_type_bytes", toJson ((← ppExpr erasedType).pretty.toUTF8.size)),
        ("proof_erasure_definitionally_equal", Json.bool true)] ++ valueFields))
    return Json.mkObj [
      ("diagnostic_only", Json.bool true),
      ("kernel_or_comparator_certification", Json.bool false),
      ("declarations", toJson rows)]
  IO.FS.writeFile "statement_dependencies.json" result.compress
  logInfo "Statement dependency diagnostic complete; no publication/proof gate closed."

#inspect_statement
