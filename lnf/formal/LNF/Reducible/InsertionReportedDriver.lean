module

public import LNF.Reducible.InsertionTreeDriver
public import LNF.Reducible.InsertionNonTreeDriver

public section

/-!
Complete abstract insertion action at the paper's D1--D3 backend interface.
D1 is supplied by old/current ValidInput. D2 supplies the ACTUAL current
target subtree and unchanged outside parents on the current TREE path.
D3 supplies an unchanged jungle, including timestamps, on every non-TREE
path. The action computes all guards, collectors, repair and ordered commits.
Physical DFS/Python/cache/container/transaction refinement and costs remain
separate. Original papers and verified source failures are retained.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Primitive insertion backend report: stable registry, one ordinary
edge insertion, NONE precisely on the non-TREE/fixed-jungle path, and the
whole CURRENT target subtree on the adopted TREE path. No current loop
array, successful repair, header selection, verdict or caller output is
supplied as an input correctness certificate. -/
@[expose] def InsertionReportContract (old current : CollapseInputs V) (source target : V)
    (moved : Option (List V)) : Prop :=
  current.vertices = old.vertices ∧
    (∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) ∧
    (moved = none → ¬ current.jungle.realTreeEdge source target ∧ current.jungle = old.jungle) ∧
    (∀ nodes, moved = some nodes → current.jungle.realTreeEdge source target ∧
      (∀ v, v ∈ nodes ↔ current.jungle.Anc target v) ∧
      (∀ v, v ∉ nodes → old.jungle.parent v = current.jungle.parent v))

/-- Literal registry/edge equations and D3 identify the whole non-TREE
current input, including jungle timestamps, with the fixed-jungle insertion. -/
theorem insertionReport_nonTree_current_eq (old current : CollapseInputs V)
    (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract old current source target moved) (report : moved = none) :
    current = withBackEdge old source target true := by
  have vertices := contract.1
  have edges : current.edge = (withBackEdge old source target true).edge :=
    funext (fun a => funext (fun b => contract.2.1 a b))
  have jungle := (contract.2.2.1 report).2
  cases old
  cases current
  dsimp only [withBackEdge] at vertices edges jungle ⊢
  cases vertices
  cases edges
  cases jungle
  rfl

/-- Entire reported insertion action. NONE dispatches the literal total
self/forward/back/cross caller; SOME derives the TREE interface from the
current subtree report and runs the actual two forest phases and commit. -/
@[expose] def executeSourceInsertionReported (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (source target : V)
    (moved : Option (List V)) (contract : InsertionReportContract old current source target moved) :
    Option (MaintainedState V) :=
  have registered : ∀ v, v ∈ current.vertices := by
    intro v
    rw [contract.1]
    exact oldRegistered v
  if report : moved = none then
    have notTree : ¬ old.jungle.realTreeEdge source target := by
      intro tree
      apply (contract.2.2.1 report).1
      rw [(contract.2.2.1 report).2]
      exact tree
    executeSourceInsertionMaintainedNonTree old oldRegistered oldUnique state forest source target notTree
  else
    let nodes := moved.getD []
    have reported : moved = some nodes := by
      cases moved with
      | none => exact False.elim (report rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes reported
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) := Or.inr ⟨target, info.2.1⟩
    executeSourceInsertionAdoptingTree old current oldRegistered oldUnique registered state forest nodes region info.2.2 source target

/-- Complete abstract reported insertion rejects EXACTLY non-HU current
input in ALL classes and TREE geometries. D1--D3 and primitive old invariant
derive all computed guards and phase outcomes; no current HU or successful
forest/caller output certificate is supplied. -/
theorem executeSourceInsertionReported_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract old current source target moved) :
    executeSourceInsertionReported old current oldRegistered oldUnique state oldInvariant.1 source target moved contract = none ↔
      ¬ HUreducible (collapseGraph current) none := by
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  unfold executeSourceInsertionReported
  dsimp only
  split
  · rename_i report
    have notTree : ¬ old.jungle.realTreeEdge source target := by
      intro tree
      apply (contract.2.2.1 report).1
      rw [(contract.2.2.1 report).2]
      exact tree
    have currentEq := insertionReport_nonTree_current_eq old current source target moved contract report
    have currentValid : ValidInput (withBackEdge old source target true) := by rw [← currentEq]; exact valid
    have verdict := executeSourceInsertionMaintainedNonTree_none_iff old oldValid source target currentValid oldRegistered
      oldUnique state oldInvariant.1 notTree
    rw [← currentEq] at verdict
    exact verdict
  · rename_i notNone
    let nodes := moved.getD []
    have report : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes report
    exact executeSourceInsertionAdoptingTree_none_iff old current oldValid valid oldRegistered oldUnique registered contract.1
      state oldInvariant nodes source target info.1 info.2.1 info.2.2 contract.2.1

/-- EVERY actual accepted whole reported insertion has full maintained
R1--R3 and exact counters. All branch/intermediate outcomes are internal,
and actual current HU or the desired final forest is not assumed. -/
theorem executeSourceInsertionReported_some_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract old current source target moved) {final : MaintainedState V}
    (returned : executeSourceInsertionReported old current oldRegistered oldUnique state oldInvariant.1 source target moved contract = some final) :
    MaintainedInvariant current final := by
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  unfold executeSourceInsertionReported at returned
  dsimp only at returned
  split at returned
  · rename_i report
    have notTree : ¬ old.jungle.realTreeEdge source target := by
      intro tree
      apply (contract.2.2.1 report).1
      rw [(contract.2.2.1 report).2]
      exact tree
    have currentEq := insertionReport_nonTree_current_eq old current source target moved contract report
    have currentValid : ValidInput (withBackEdge old source target true) := by rw [← currentEq]; exact valid
    have correct := executeSourceInsertionMaintainedNonTree_some_invariant old oldValid source target currentValid oldRegistered
      oldUnique state oldInvariant notTree returned
    rw [← currentEq] at correct
    exact correct
  · rename_i notNone
    let nodes := moved.getD []
    have report : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes report
    exact executeSourceInsertionAdoptingTree_some_invariant old current oldValid valid oldRegistered oldUnique registered contract.1
      state oldInvariant nodes source target info.1 info.2.1 info.2.2 contract.2.1 returned

/-- Explicit paper R1/R2/R3 for the SAME entire reported action, including
current static-oracle equality, all semantic types and both counters. -/
theorem executeSourceInsertionReported_some_r1_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract old current source target moved) {final : MaintainedState V}
    (returned : executeSourceInsertionReported old current oldRegistered oldUnique state oldInvariant.1 source target moved contract = some final) :
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  have correct := executeSourceInsertionReported_some_invariant old current oldValid valid oldRegistered oldUnique state oldInvariant
    source target moved contract returned
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  have unique : current.vertices.Nodup := by rw [contract.1]; exact oldUnique
  exact ⟨correct, forest_exact_dominance_nested current registered unique final correct.1,
    maintained_types_counts_exact current registered unique final correct⟩

/-- Primitive current HU derives an ACTUAL accepted complete reported
insertion and its maintained invariant, without any supplied phase result. -/
theorem executeSourceInsertionReported_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract old current source target moved) (hu : HUreducible (collapseGraph current) none) :
    ∃ final, executeSourceInsertionReported old current oldRegistered oldUnique state oldInvariant.1 source target moved contract = some final ∧
      MaintainedInvariant current final := by
  cases returned : executeSourceInsertionReported old current oldRegistered oldUnique state oldInvariant.1 source target moved contract with
  | none => exact False.elim ((executeSourceInsertionReported_none_iff old current oldValid valid oldRegistered oldUnique state
      oldInvariant source target moved contract).mp returned hu)
  | some final => exact ⟨final, rfl, executeSourceInsertionReported_some_invariant old current oldValid valid oldRegistered oldUnique
      state oldInvariant source target moved contract returned⟩

/-- Abstract publication wrapper. Accepted action publishes the current
input and computed arrays together; rejection returns the literal complete
old snapshot. This is not a physical DFS/Python rollback refinement. -/
@[expose] def insertReportedClient (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) : OperationResult V :=
  match executeSourceInsertionReported before.input current oldRegistered oldUnique before.loops forest source target moved contract with
  | none => { accepted := false, snapshot := before }
  | some final => { accepted := true, snapshot := { input := current, loops := final } }

/-- Actual abstract client's Boolean acceptance is exactly current HU. -/
theorem insertReportedClient_accepted_iff (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).accepted = true ↔
      HUreducible (collapseGraph current) none := by
  constructor
  · intro accepted
    apply Classical.byContradiction
    intro irreducible
    have rejected := (executeSourceInsertionReported_none_iff before.input current oldValid valid oldRegistered oldUnique before.loops
      oldInvariant source target moved contract).mpr irreducible
    simp only [insertReportedClient, rejected] at accepted
    contradiction
  · intro hu
    obtain ⟨final, returned, _⟩ := executeSourceInsertionReported_hu_accepts before.input current oldValid valid oldRegistered oldUnique
      before.loops oldInvariant source target moved contract hu
    simp only [insertReportedClient, returned]

/-- ANY client rejection preserves the ENTIRE literal old snapshot:
graph, jungle/timestamps, headers, semantic types and both counters. -/
theorem insertReportedClient_rejected_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved)
    (rejected : (insertReportedClient before current oldRegistered oldUnique forest source target moved contract).accepted = false) :
    (insertReportedClient before current oldRegistered oldUnique forest source target moved contract).snapshot = before := by
  cases returned : executeSourceInsertionReported before.input current oldRegistered oldUnique before.loops forest source target moved contract with
  | none => simp only [insertReportedClient, returned]
  | some final => simp only [insertReportedClient, returned] at rejected; contradiction

/-- ANY accepted client publishes current input and the SAME computed full
R1--R3 state, whole oracle header equality and exact semantic types/counts. -/
theorem insertReportedClient_accepted_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved)
    (accepted : (insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract).accepted = true) :
    let result := insertReportedClient before current oldRegistered oldUnique oldInvariant.1 source target moved contract
    result.snapshot.input = current ∧ MaintainedInvariant current result.snapshot.loops ∧ DominanceNested current result.snapshot.loops ∧
      ∃ oracle, collapse current = some oracle ∧ result.snapshot.loops.headers = oracle.headers ∧
        TypesCountsExact current result.snapshot.loops oracle.bodies := by
  dsimp only
  cases returned : executeSourceInsertionReported before.input current oldRegistered oldUnique before.loops oldInvariant.1 source target moved contract with
  | none => simp only [insertReportedClient, returned] at accepted; contradiction
  | some final =>
    have correct := executeSourceInsertionReported_some_r1_r2_r3 before.input current oldValid valid oldRegistered oldUnique before.loops
      oldInvariant source target moved contract returned
    simpa only [insertReportedClient, returned] using And.intro (Eq.refl current) correct

/-- Formal read-only publication probe: the same pure action determines
the verdict but its computed state is NEVER published. Physical Python
skip-commit/DFS restoration correspondence remains a separate obligation. -/
@[expose] def probeReportedClient (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) : OperationResult V :=
  { accepted := (executeSourceInsertionReported before.input current oldRegistered oldUnique before.loops forest source target moved contract).isSome,
    snapshot := before }

/-- Whole formal probe/apply Boolean verdict agreement for every branch. -/
theorem probeReportedClient_accepted_eq (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (probeReportedClient before current oldRegistered oldUnique forest source target moved contract).accepted =
      (insertReportedClient before current oldRegistered oldUnique forest source target moved contract).accepted := by
  unfold probeReportedClient insertReportedClient
  cases executeSourceInsertionReported before.input current oldRegistered oldUnique before.loops forest source target moved contract <;> rfl

/-- The complete formal probe snapshot is EXACTLY the old snapshot for
either acceptance or rejection; no graph/state component is published. -/
theorem probeReportedClient_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (forest : ForestExact before.input before.loops) (source target : V) (moved : Option (List V))
    (contract : InsertionReportContract before.input current source target moved) :
    (probeReportedClient before current oldRegistered oldUnique forest source target moved contract).snapshot = before := rfl

end LNF.Reducible
