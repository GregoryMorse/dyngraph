module
public meta import Lean
import all RefereeArithmeticSolution
import all PublicationArithmeticModels
set_option maxHeartbeats 2000000
public meta section
open Lean Elab Command

elab "#check_referee_bound_helpers" : command => do
  let source ← liftIO <| Lean.importModules
    #[{module := `RefereeArithmeticChallenge, importAll := true}] (← getOptions)
  let native ← getEnv
  let names : Array Name := #[
    ``ReducibleFlow.Statement.arithmetic_source_tuple_index_lt,
    ``ReducibleFlow.Statement.arithmetic_census_word_index_lt,
    ``ReducibleFlow.Statement.arithmetic_census_orbit_index_lt]
  let mut rows : Array Json := #[]
  for name in names do
    if name.toString.contains "._proof_" || name.toString.startsWith "_private." then
      throwError "Only explicitly named public bounds are allowed: {name}"
    unless (← Lean.withEnv source <| Lean.findDeclarationRangesCore? name).isSome do
      throwError "Challenge helper has no compiler-backed declaration range: {name}"
    let some (.thmInfo input) := source.find? name
      | throwError "Source helper is not an actual theorem: {name}"
    let some (.thmInfo output) := native.find? name
      | throwError "Native helper is not an actual theorem: {name}"
    unless input.levelParams == output.levelParams && input.type == output.type do
      throwError "Bound helper full type/universe mismatch: {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unpermitted native helper axiom: {name}"
    rows := rows.push <| Json.mkObj [
      ("name",toJson name.toString), ("source_kind",toJson "theorem"),
      ("native_kind",toJson "theorem"), ("exact_type_equal",Json.bool true),
      ("source_declaration_range",Json.bool true),
      ("universe_parameters_equal",Json.bool true),
      ("native_axioms",toJson (axioms.map Name.toString))]
  IO.FS.writeFile "referee_generated_helper_targets.json" (Json.mkObj [
    ("source_module",toJson "RefereeArithmeticChallenge"),
    ("native_context",toJson "InspectRefereeHelperTargets"),
    ("native_model_body_import",toJson "PublicationArithmeticModels"),
    ("all_helpers_checked",Json.bool true), ("helpers",Json.arr rows)]).pretty

#check_referee_bound_helpers
