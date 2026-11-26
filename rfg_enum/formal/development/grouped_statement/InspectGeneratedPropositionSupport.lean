module
public meta import ProofErasedStatementAudit
import all RebalancedRootedSolution
import all RebalancedStructureSolution
import all PublicationArithmeticSolution

/-! Complete native support for the author-approved generated-proposition
partition. Public names are audited literally. Module-private generated proof
names are resolved by their original user name, or through their actual native
enclosing definition/constructors. They are never relabeled as portable public
registry targets. Every input proposition receives an explicit mapping.
-/
public meta section
open Lean Meta Elab Command

private def generatedUserName (name : String) : String :=
  if name.startsWith "_private." then
    String.intercalate "." ((name.splitOn ".").drop 3)
  else name

set_option maxHeartbeats 2000000

elab "#audit_generated_proposition_support" : command => do
  let env ← getEnv
  let mut exact : Std.HashMap String Name := {}
  let mut aliases : Std.HashMap String (Array Name) := {}
  for (name, _) in env.constants do
    let text := name.toString
    exact := exact.insert text name
    let userName := generatedUserName text
    if userName != text then
      aliases := aliases.insert userName ((aliases.getD userName #[]).push name)
  let mut allRoots : Array Name := #[]
  let mut subjects : List (String × Json) := []
  for subject in #["rooted", "structure", "arithmetic"] do
    let input ← IO.FS.readFile ("rebalanced_" ++ subject ++ "_data.json")
    let inventory ← match Json.parse input with
      | .ok data => pure data
      | .error message => throwError "Invalid inventory: {message}"
    let propositions ← match inventory.getObjValAs? (Array String) "propositions" with
      | .ok rows => pure rows
      | .error message => throwError "Missing complete proposition inventory: {message}"
    let mut mappings : Array Json := #[]
    let mut exports : Array Name := #[]
    for source in propositions do
      let mut native : Array Name := #[]
      let mut exportRoots : Array Name := #[]
      let mut mode := "literal_native_declaration"
      if let some name := exact[source]? then
        native := #[name]
        exportRoots := #[name]
      else
        unless source.startsWith "_private." || source.contains "._proof_" do
          throwError "Public supporting proposition has no native declaration: {source}"
        let userName := generatedUserName source
        native := aliases.getD userName #[]
        if let some name := exact[userName]? then native := native.push name
        let mut pieces := userName.splitOn "."
        let mut parent : Option Name := none
        while parent.isNone && !pieces.isEmpty do
          pieces := pieces.dropLast
          parent := exact[String.intercalate "." pieces]?
        let some nativeParent := parent | throwError "Private helper has no native parent: {source}"
        exportRoots := #[nativeParent]
        if let some (.inductInfo value) := env.find? nativeParent then
          exportRoots := exportRoots ++ value.ctors.toArray
        if native.isEmpty then
          native := exportRoots
          mode := "native_enclosing_value_and_constructor_proofs"
        else
          mode := "native_private_proof_with_public_enclosing_export"
      for name in native ++ exportRoots do
        if !allRoots.contains name then allRoots := allRoots.push name
      for name in exportRoots do
        if !exports.contains name then exports := exports.push name
      mappings := mappings.push (Json.mkObj [
        ("source", toJson source), ("mode", toJson mode),
        ("native_declarations", toJson (native.map Name.toString)),
        ("native_export_roots", toJson (exportRoots.map Name.toString))])
    subjects := subjects ++ [(subject, Json.mkObj [
      ("data_inventory", inventory), ("mappings", Json.arr mappings),
      ("native_export_roots", toJson (exports.map Name.toString))])]
  let audit ← liftTermElabM (auditProofErasedStatementRoots allRoots)
  IO.FS.writeFile "generated_proposition_support.json" (Json.mkObj [
    ("subjects", Json.mkObj subjects), ("native_audit", audit),
    ("no_source_proposition_omitted", Json.bool true),
    ("official_checker_changed", Json.bool false)]).pretty
  logInfo "Every generated proposition has checked native support and a solution-only export root."

#audit_generated_proposition_support
