module
public meta import Lean
import all RefereeRootedSolution
import all RefereeStructureSolution
import all RefereeArithmeticSolution
import all PublicationArithmeticModels
public meta section
open Lean Elab Command

private def diagnosticKind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | _ => "other"

private def diagnosticHint : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular height => "regular:" ++ toString height.toNat

/- Read-only diagnostic; never a release theorem or registry target. -/
elab "#inspect_referee_definition" : command => do
  let planText ← IO.FS.readFile "AUDIT_PLAN.json"
  let .ok plan := Json.parse planText | throwError "Invalid audit plan"
  let mut rows : Array Json := #[]
  let subject := (← IO.getEnv "RFG_REFEREE_DIAGNOSTIC_SUBJECT").getD "Rooted"
  unless #["Rooted", "Structure", "Arithmetic"].contains subject do throwError "Invalid diagnostic subject"
  for subject in #[subject] do
    let moduleName := ("Referee" ++ subject ++ "Challenge").toName
    let source ← liftIO <| Lean.importModules
      #[{ module := moduleName, importAll := true }] (← getOptions)
    let nativeEnv ← getEnv
    let names : Array String := if subject == "Structure" then #[
      "ReducibleFlow.Statement.bareCompleteBlock", "ReducibleFlow.Statement.bareBlockTerms",
      "ReducibleFlow.Statement.cScale", "ReducibleFlow.Statement.cMul",
      "ReducibleFlow.Statement.cAdams", "ReducibleFlow.Statement.cZero",
      "ReducibleFlow.Statement.sExp", "ReducibleFlow.Statement.sProduct",
      "ReducibleFlow.Statement.sCompose", "ReducibleFlow.Statement.sQuotient",
      "ReducibleFlow.Statement.sLog", "ReducibleFlow.Statement.unrootedUEEOperator",
      "ReducibleFlow.Statement.eulerTrace",
      "ReducibleFlow.Formal.electionAVBlockPhi"]
      else if subject == "Arithmetic" then #["ReducibleFlow.Statement.PublicationArithmeticData4._proof_4"]
      else #["ReducibleFlow.Formal.unitPoolNumericProfile"]
    let mut pending := names.toList
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let text := pending.head!
      pending := pending.tail!
      let name := text.toName
      if seen.contains name then continue
      seen := seen.insert name
      let sourceMatches := (source.find? name).toList.map fun info => (name, info)
      let nativeMatches := (nativeEnv.find? name).toList.map fun info => (name, info)
      rows := rows.push <| Json.mkObj [
        ("subject", toJson subject), ("name", toJson text),
        ("source_candidates", toJson (sourceMatches.map fun (n,i) => (n.toString,diagnosticKind i))),
        ("native_candidates", toJson (nativeMatches.map fun (n,i) => (n.toString,diagnosticKind i)))]
      if let some (.defnInfo input) := source.find? name then
        if let some (.defnInfo native) := nativeEnv.find? name then
          if input.value != native.value || input.hints != native.hints then
            let left := input.value.getUsedConstants
            let right := native.value.getUsedConstants
            for dependency in left ++ right do
              if dependency.toString.startsWith "ReducibleFlow." && !seen.contains dependency then
                pending := dependency.toString :: pending
            rows := rows.push <| Json.mkObj [
              ("subject", toJson subject), ("name", toJson text),
              ("hints_equal", toJson (input.hints == native.hints)),
              ("source_hint", toJson (diagnosticHint input.hints)),
              ("native_hint", toJson (diagnosticHint native.hints)),
              ("type_equal", toJson (input.type == native.type)),
              ("value_equal", toJson (input.value == native.value)),
              ("source_only_constants", toJson (left.filter fun n => !right.contains n)),
              ("native_only_constants", toJson (right.filter fun n => !left.contains n))]
      if let some (.thmInfo input) := source.find? name then
        if let some (.thmInfo native) := nativeEnv.find? name then
          rows := rows.push <| Json.mkObj [
            ("subject", toJson subject), ("name", toJson text),
            ("source_kind", toJson "theorem"), ("native_kind", toJson "theorem"),
            ("type_equal", toJson (input.type == native.type)),
            ("value_equal", toJson (input.value == native.value)),
            ("source_only_constants", toJson (input.value.getUsedConstants.filter fun n =>
              !native.value.getUsedConstants.contains n)),
            ("native_only_constants", toJson (native.value.getUsedConstants.filter fun n =>
              !input.value.getUsedConstants.contains n)),
            ("source_proof", toJson ((reprStr input.value).take 12000).toString),
            ("native_proof", toJson ((reprStr native.value).take 12000).toString)]
  IO.FS.writeFile "referee_definition_diagnostic.json" (Json.arr rows).pretty
  logInfo m!"Read-only mismatching-definition inventory: {rows.size} entries"

#inspect_referee_definition
