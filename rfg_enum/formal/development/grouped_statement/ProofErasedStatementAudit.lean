module
public meta import Lean

/-! Dependency inspection for a mathematical statement, not a proof export.
All declaration types and all non-proof computation are traversed. Proof terms
inside data values are excluded from this dependency closure, but the complete
original proofs still undergo the unchanged permitted-axiom audit below.
Predicates and proposition-valued definitions are NOT proofs and stay visible.
The established literal inspectors and their receipts are left unchanged. -/
public meta section
open Lean Meta Elab Command

def auditProofErasedStatementRoots (roots : Array Name) : TermElabM Json := do
  let env ← getEnv
  let permitted := #[`propext, `Quot.sound, `Classical.choice]
  let mut axioms : Array Json := #[]
  for name in roots do
    let found ← Lean.collectAxioms name
    for axiomName in found do
      unless permitted.contains axiomName do
        throwError "Prohibited axiom {axiomName} in {name}"
    axioms := axioms.push (Json.mkObj [("name", toJson name.toString),
      ("axioms", toJson (found.map Name.toString))])
  let mut queue := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut rows : Array Json := #[]
  let mut erasedProofTerms := 0
  while !queue.isEmpty do
    let name := queue.head!
    queue := queue.tail!
    if seen.contains name then continue
    seen := seen.insert name
    unless name.toString.startsWith "ReducibleFlow." do continue
    let some info := env.find? name | throwError "Missing declaration {name}"
    let refs ← IO.mkRef ({} : Std.HashSet Name)
    let visitType (expression : Expr) : CoreM Unit := do
      let _ ← Core.transform expression (pre := fun e => do
        match e with
        | .const n _ => refs.modify (·.insert n)
        | .proj n _ _ => refs.modify (·.insert n)
        | _ => pure ()
        return .continue)
    let skipped ← IO.mkRef 0
    let visitData (expression : Expr) : MetaM Unit := do
      let _ ← Meta.transform expression (pre := fun e => do
        if ← isProof e then
          skipped.modify (· + 1)
          return .done e
        match e with
        | .const n _ => refs.modify (·.insert n)
        | .proj n _ _ => refs.modify (·.insert n)
        | _ => pure ()
        return .continue)
    visitType info.type
    let mut kind := "other"
    match info with
    | .defnInfo value => kind := "definition"; visitData value.value
    | .thmInfo _ => kind := "theorem"
    | .inductInfo _ =>
        kind := "inductive"
        for (child, _) in env.constants do
          if child.toString.startsWith (name.toString ++ ".") then
            if let some (.ctorInfo _) := env.find? child then refs.modify (·.insert child)
    | .ctorInfo _ => kind := "constructor"
    | .recInfo _ => kind := "recursor"
    | .axiomInfo _ =>
        unless ← isProp info.type do throwError "Nonpropositional opaque declaration {name}"
        if name.toString.contains "._proof_" then kind := "auxiliary_proof"
    | .opaqueInfo _ =>
        unless ← isProp info.type do throwError "Nonpropositional opaque body {name}"
        kind := "auxiliary_proof"
    | _ => pure ()
    erasedProofTerms := erasedProofTerms + (← skipped.get)
    let dependencies := (← refs.get).toArray
    queue := dependencies.toList ++ queue
    let sourceModule := match env.getModuleIdxFor? name with
      | some index => env.header.moduleNames[index.toNat]!.toString
      | none => ""
    rows := rows.push (Json.mkObj [("name", toJson name.toString), ("kind", toJson kind),
      ("source_module", toJson sourceModule), ("dependencies", toJson (dependencies.map Name.toString))])
  return Json.mkObj [("whole_paper_complete", Json.bool false),
    ("permitted_axioms_only", Json.bool true), ("root_axioms", Json.arr axioms),
    ("roots", toJson (roots.map Name.toString)), ("declarations", Json.arr rows),
    ("declaration_types_traversed_without_erasure", Json.bool true),
    ("data_proof_subterms_skipped", toJson erasedProofTerms),
    ("nonproof_computation_erased", Json.bool false),
    ("official_comparator_pass", Json.bool false)]

elab "#audit_proof_erased " "[" roots:ident,* "]" " to " file:str : command => do
  let report ← liftTermElabM (auditProofErasedStatementRoots (roots.getElems.map Syntax.getId))
  IO.FS.writeFile file.getString report.pretty
  logInfo "Proof-erased statement closure and complete original proof-axiom audit passed."
