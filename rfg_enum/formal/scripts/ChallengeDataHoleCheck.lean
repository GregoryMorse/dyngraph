module
public meta import Lean
import all Challenge

open Lean Elab Command Meta
set_option maxHeartbeats 2000000

/- Deliberate implementation holes are allowed only for explicitly reviewed,
fully characterized selected definitions (Palomar CONTRIBUTING 2.3).
All other computational holes remain forbidden. This is not a fidelity pass. -/
elab "#audit_challenge_data_holes" : command => do
  let config ← ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let allowed ← ofExcept (config.getObjValAs? (Array String) "definition_names")
  let expected := #["ReducibleFlow.Formal.labeledRootedExpression", "ReducibleFlow.Formal.labeledSourceExpression",
    "ReducibleFlow.Formal.finListing", "ReducibleFlow.Formal.rootedFamilySetoid",
    "ReducibleFlow.Formal.encodeFamily", "ReducibleFlow.Formal.decodeFamily",
    "ReducibleFlow.Formal.ValidHeaderNumber", "ReducibleFlow.Formal.RootSubsetNumber",
    "ReducibleFlow.Formal.HeaderDistribution", "ReducibleFlow.Formal.StrongSimpleNumber",
    "ReducibleFlow.Formal.SomewhereStrongNumber", "ReducibleFlow.Formal.StrongRootNumber",
    "ReducibleFlow.Formal.instDecidableEqLabeledTableAddress",
    "ReducibleFlow.Formal.SourceSinkNumber", "ReducibleFlow.Formal.RootedExitNumber",
    "ReducibleFlow.Formal.CachedIntExpr.intermediates", "ReducibleFlow.Formal.CachedIntExpr.bitWork",
    "ReducibleFlow.Formal.cachedExecutionIntermediates", "ReducibleFlow.Formal.cachedProgramBitWork",
    "ReducibleFlow.Formal.Factorial", "ReducibleFlow.Formal.rationalSeriesShift",
    "ReducibleFlow.Formal.rationalSeriesExp", "ReducibleFlow.Formal.rationalSeriesPower",
    "ReducibleFlow.Formal.attachReturn",
    "ReducibleFlow.Formal.sccSetoid", "ReducibleFlow.Formal.electionRelation",
    "ReducibleFlow.Formal.publicationElectionStrongNumber",
    "ReducibleFlow.Formal.blockVertex", "ReducibleFlow.Formal.returnRelation",
    "ReducibleFlow.Formal.SourceElectionModeValid",
    "ReducibleFlow.Formal.subtypeListing",
    "ReducibleFlow.Formal.quotientListing",
    "ReducibleFlow.Formal.predicateListing",
    "ReducibleFlow.Formal.unrootedPartitionListing",
    "ReducibleFlow.Formal.partitionMassVectorListing",
    "ReducibleFlow.Formal.somewhereStrongGraphListing",
    "ReducibleFlow.Formal.edgeListing",
    "ReducibleFlow.Formal.partitionBlockListing",
    "ReducibleFlow.Formal.graphOutDegree",
    "ReducibleFlow.Formal.graphMassWeight",
    "ReducibleFlow.Formal.unpointedHeaderMass",
    "ReducibleFlow.Formal.retainedBlockTotalMass",
    "ReducibleFlow.Formal.blockUnsignedMassFactor",
    "ReducibleFlow.Formal.partitionVectorHeaderMass",
    "ReducibleFlow.Formal.mergePartition", "ReducibleFlow.Formal.discretePartition",
    "ReducibleFlow.Formal.publicationSinkListing", "ReducibleFlow.Formal.publicationComponentSize", "ReducibleFlow.Formal.publicationCoreReturnWeight"]
  unless allowed == expected do
    throwError "Unreviewed change to constrained implementation declarations"
  let ledger ← ofExcept (Json.parse (← IO.FS.readFile "CONSTRAINED_IMPLEMENTATIONS.json"))
  let rows ← ofExcept (ledger.getObjValAs? (Array Json) "implementations")
  let selected ← ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let mut characterized : Array String := #[]
  for row in rows do
    if (row.getObjValAs? String "Challenge_value_mode").toOption == some "equationally_characterized" then
      let name ← ofExcept (row.getObjValAs? String "name")
      let constraints ← ofExcept (row.getObjValAs? (Array String) "selected_constraints")
      unless allowed.contains name && !constraints.isEmpty && constraints.all selected.contains do
        throwError "Unselected implementation or characterization: {name}"
      characterized := characterized.push name
  let report ← liftTermElabM do
    let env ← getEnv
    let mut checked : Array String := #[]
    for (name, info) in env.constants do
      let some index := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[index.toNat]! != `Challenge then continue
      let .defnInfo definition := info | continue
      if ← isProof definition.value then continue
      let _ ← Meta.transform definition.value (pre := fun expression => do
        if ← isProof expression then return .done expression
        if expression.isSorry then
          unless characterized.contains name.toString do
            throwError "Unconstrained computational definition hole in {name}: {expression}"
        return .continue)
      checked := checked.push name.toString
    return Json.mkObj [
      ("no_unconstrained_computational_definition_holes", Json.bool true),
      ("computational_holes_only_in_reviewed_characterized_definitions", Json.bool true),
      ("equationally_characterized_Challenge_implementations", toJson characterized),
      ("reviewed_implementation_declarations", toJson allowed),
      ("constraint_review", toJson "CONSTRAINED_IMPLEMENTATIONS.json: exhaustive equations, non-proof projections or exact population cardinality, all selected"),
      ("checked_definitions", toJson checked),
      ("proof_placeholders_deliberately_allowed_in_Challenge", Json.bool true),
      ("Solution_not_imported_by_this_control", Json.bool true),
      ("not_a_statement_fidelity_or_Comparator_pass", Json.bool true)]
  IO.FS.writeFile "evidence/CONSTRAINED_DATA_HOLES.json" report.pretty
  logInfo "Only reviewed, fully characterized implementation holes; all constraints remain selected for Comparator."

#audit_challenge_data_holes
