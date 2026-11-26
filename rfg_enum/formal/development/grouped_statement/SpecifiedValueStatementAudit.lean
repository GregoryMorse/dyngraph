module
public meta import ProofErasedStatementAudit

/-! A typed boundary for a named implementation with an independent unique
mathematical specification. This does not approve arbitrary data holes. A
binding must have a satisfaction theorem and a theorem that every satisfying
value equals the actual implementation. Its native implementation and proofs
are still included in the full permitted-axiom audit. -/
public meta section
open Lean Meta Elab Command

structure SpecifiedValueBinding where
  implementation : Name
  specification : Name
  satisfaction : Name
  uniqueness : Name

def inspectSpecifiedValueBinding (binding : SpecifiedValueBinding) : TermElabM Json := do
  let env ← getEnv
  let some (.defnInfo implementation) := env.find? binding.implementation |
    throwError "Named implementation must be an actual defined value: {binding.implementation}"
  let value ← mkConstWithFreshMVarLevels binding.implementation
  if ← isProof value then throwError "A named implementation cannot be a proof"
  let some satisfaction := env.find? binding.satisfaction |
    throwError "Missing satisfaction theorem {binding.satisfaction}"
  let some uniqueness := env.find? binding.uniqueness |
    throwError "Missing uniqueness theorem {binding.uniqueness}"
  let specified ← mkAppM binding.specification #[value]
  unless ← isDefEq satisfaction.type specified do
    throwError "Satisfaction theorem does not assert the specified implementation"
  forallTelescope uniqueness.type fun arguments conclusion => do
    unless arguments.size == 2 do
      throwError "Uniqueness theorem must quantify a candidate and its specification proof"
    let expectedHypothesis ← mkAppM binding.specification #[arguments[0]!]
    unless ← isDefEq (← inferType arguments[1]!) expectedHypothesis do
      throwError "Uniqueness theorem has the wrong specification premise"
    unless ← isDefEq conclusion (← mkEq arguments[0]! value) do
      throwError "Uniqueness theorem does not identify every candidate with the implementation"
  let dependencies ← IO.mkRef ({} : Std.HashSet Name)
  let _ ← Core.transform implementation.type (pre := fun expression => do
    match expression with
    | .const name _ => dependencies.modify (·.insert name)
    | .proj name _ _ => dependencies.modify (·.insert name)
    | _ => pure ()
    return .continue)
  let specificationClosure ← auditProofErasedStatementRoots #[binding.specification]
  return Json.mkObj [
    ("implementation", toJson binding.implementation.toString),
    ("specification", toJson binding.specification.toString),
    ("satisfaction", toJson binding.satisfaction.toString),
    ("uniqueness", toJson binding.uniqueness.toString),
    ("typed_satisfaction_and_uniqueness_checked", Json.bool true),
    ("implementation_type_dependencies", toJson ((← dependencies.get).toArray.map Name.toString)),
    ("specification_closure", specificationClosure)]

def auditSpecifiedStatementRoots (roots : Array Name)
    (bindings : Array SpecifiedValueBinding) : TermElabM Json := do
  let mut bindingReports : Array Json := #[]
  let mut allRoots := roots
  for binding in bindings do
    bindingReports := bindingReports.push (← inspectSpecifiedValueBinding binding)
    allRoots := allRoots.push binding.implementation
    allRoots := allRoots.push binding.satisfaction
    allRoots := allRoots.push binding.uniqueness
  let native ← auditProofErasedStatementRoots allRoots
  return Json.mkObj [("native_audit", native), ("bindings", Json.arr bindingReports),
    ("principal_roots", toJson (roots.map Name.toString)),
    ("official_comparator_pass", Json.bool false),
    ("whole_paper_complete", Json.bool false)]

elab "#audit_specified " "[" roots:ident,* "]" " using "
    implementation:ident " : " specification:ident " by "
    satisfaction:ident " unique " uniqueness:ident " to " file:str : command => do
  let binding : SpecifiedValueBinding := ⟨implementation.getId, specification.getId,
    satisfaction.getId, uniqueness.getId⟩
  let report ← liftTermElabM (auditSpecifiedStatementRoots
    (roots.getElems.map Syntax.getId) #[binding])
  IO.FS.writeFile file.getString report.pretty
  logInfo "Typed named-value specification, uniqueness and complete native axiom audit passed."
