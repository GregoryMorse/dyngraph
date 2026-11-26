module

public import LNF.Reducible.SourceUfRestoreGraphFrames
import LNF.Reducible.SourceUfRejectPairedRollback
import LNF.Reducible.SourceUfRejectCallerInputs
import LNF.Reducible.SourceUfDryCallForestReceiver
import LNF.Reducible.SourceUfDryCallRestoreStorage
import LNF.Reducible.SourceUfDryCallStorage

public section

/-! Complete reject() graph frame through the actual restore helper. Every helper-entry
premise (tuple, tree registry, succ/djs_forest reads, ownership, graph dictionaries and
cell sets) is derived from the original capture, registration, edge, DFS, dry-call and
cleanup history; no AFTER content, outer-memory certificate or oracle is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem capture_childRead {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    cases dfs with
    | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField

private theorem discard_registry {before after : OwnedHeap} {dictionary target : Nat} {key value : Int}
    {had : Bool} (registry : GraphCellRegistry before target)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    GraphCellRegistry after target := by
  cases run with
  | skip => exact registry
  | discard read call =>
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · rw [same]; exact registry
    · exact graphRegistry_set registry mutation

private theorem cleanup_registry {before after : OwnedHeap} {succ pred target : Nat} {x y : Int}
    {hadSucc hadPred : Bool} (registry : GraphCellRegistry before target)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    GraphCellRegistry after target := by
  cases run with
  | cleanup first second => exact discard_registry (discard_registry registry first) second

private theorem tree_nonSet {before after : OwnedHeap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (frame : NonSetHeapFrame before.heap after.heap)
    (owners : after.owners = before.owners) : TreeFieldRegistry after tree := by
  obtain ⟨entries, order, typed⟩ := registry.attributes
  have treeFrame := frame _ _ typed trivial
  refine ⟨by rw [owners]; exact registry.owned, ⟨entries, order, treeFrame.trans typed⟩, ?_⟩
  intro name role declared receiver read
  have original : readAttribute before.heap (.reference tree) name = some receiver := by
    simpa [readAttribute, treeFrame] using read
  obtain ⟨address, reference, owned⟩ := registry.fields name role declared receiver original
  exact ⟨address, reference, by rw [owners]; exact owned⟩

private theorem caller_chain {before captured registered inserted probed : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed) :
    CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      (∀ address role, before.owners address = some role → probed.owners address = some role) := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have actual := sourceCallerInsertionDfsRun_result insertedStorage dfs
  refine ⟨registeredStorage, actual.1, ?_⟩
  intro address role owned
  have atRegistered := reg.2.2 address role (owners address role owned)
  have atInserted : inserted.owners address = some role := by
    simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
  exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs address role atInserted

/-- The restore helper leaves both graph dictionaries and every referenced row set exactly as
    the cleaned rejection state, hence (paired rollback) as the registered state before the
    trial edge. Entry premises are derived, not assumed. -/
theorem sourceUfReject_restoreHelper_graphFrame_registered {before captured registered inserted probed dryAfter cleaned final : OwnedHeap}
    {self successors predecessors token successor predecessor : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (targetRoles : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
        targets.parents, targets.types] → ∃ role, before.owners target = some role ∧ role ≠ .privateStorage 5)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (succRead : readSubscript registered.heap (.reference successors) (.integer x) = some (.reference successor))
    (predRead : readSubscript registered.heap (.reference predecessors) (.integer y) = some (.reference predecessor))
    {hadSucc hadPred : Bool}
    (succFlag : hadSucc = true ↔ nativeSetMembers registered.heap successor y)
    (predFlag : hadPred = true ↔ nativeSetMembers registered.heap predecessor x)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    final.heap successors = registered.heap successors ∧ final.heap predecessors = registered.heap predecessors ∧
    ∀ dictionary, (dictionary = successors ∨ dictionary = predecessors) → ∀ key cell,
      readSubscript registered.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers registered.heap cell := by
  have chain := caller_chain storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed
    parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned capture registration edge dfs
  have insertedStorage := sourceCallerEdgeRun_storage chain.1 edge
  have rollback := sourceUfReject_pairedGraphRollback chain.1 succRead predRead succFlag predFlag edge dfs dry cleanup
  have graph := sourceUfReject_graphRows_afterDryCall insertedStorage dfs dry
  have succCleaned : GraphCellRegistry cleaned successors := cleanup_registry graph.1 cleanup
  have predCleaned : GraphCellRegistry cleaned predecessors := cleanup_registry graph.2.1 cleanup
  have inputs := sourceUfCaller_dryRejectCleanup_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry cleanup
  have probe := sourceUfDryCall_storage chain.2.1.core.live chain.2.1.core.fields dry
  have cleanFrame := sourceUfRejectGraphCleanup_frames cleanup
  have treeRegistry : TreeFieldRegistry cleaned targets.tree := tree_nonSet probe.2.1 cleanFrame.2 cleanFrame.1
  have ownersCleaned : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanFrame.1]
    exact probe.2.2 address role (chain.2.2 address role owned)
  have originalChild := capture_childRead capture
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
    forestOwned reads items capture registration edge dfs
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using originalChild
  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry
  obtain ⟨childAttrs,childOrder,childTyped⟩ := ufReadAttribute_beforeType dryChild
  have childHeap := cleanFrame.2 _ _ childTyped (by trivial)
  have cleanChild : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,childHeap] using dryChild
  have probedForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
    forestOwned reads items capture registration edge dfs
  have dryForest := sourceUfDryCall_namedField (by decide : "djs_forest" ≠ "parent") probedForest dry
  obtain ⟨forestAttrs,forestOrder,forestTyped⟩ := ufReadAttribute_beforeType dryForest
  have forestHeap := cleanFrame.2 _ _ forestTyped (by trivial)
  have cleanForest : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,forestHeap] using dryForest
  have targetOwners : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
      targets.parents, targets.types] → cleaned.owners target ≠ some (.privateStorage 5) := by
    intro target member same
    obtain ⟨role, owned, notFive⟩ := targetRoles target member
    rw [ownersCleaned _ _ owned] at same
    exact notFive (Option.some.inj same)
  have dictFrame : ∀ dictionary, GraphCellRegistry cleaned dictionary →
      final.heap dictionary = cleaned.heap dictionary := by
    intro dictionary registry
    obtain ⟨entries,dictOrder,typed⟩ := registry.typed
    exact sourceUfInsertionRestore_graphDictionaryFrame typed registry.owned inputs.2.2.2.2.1 treeRegistry
      cleanChild cleanForest (ownersCleaned _ _ forestOwned) targetOwners run
  have succFinal := dictFrame _ succCleaned
  have predFinal := dictFrame _ predCleaned
  refine ⟨succFinal.trans rollback.1, predFinal.trans rollback.2.1, ?_⟩
  intro dictionary selected key cell read
  obtain ⟨readCleaned, membersCleaned⟩ := rollback.2.2 dictionary selected key cell read
  have registry : GraphCellRegistry cleaned dictionary := by
    rcases selected with rfl | rfl
    · exact succCleaned
    · exact predCleaned
  have dictionaryFinal := dictFrame dictionary registry
  obtain ⟨actual, values, reference, owned, setTyped⟩ := registry.cells key (.reference cell) readCleaned
  have same : cell = actual := by injection reference
  subst actual
  have rowFrame := sourceUfInsertionRestore_setFrame setTyped run
  refine ⟨by simpa only [readSubscript,dictionaryFinal] using readCleaned, ?_⟩
  have members : nativeSetMembers final.heap cell = nativeSetMembers cleaned.heap cell := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,rowFrame]
  exact members.trans membersCleaned

end LNF.Reducible.DfsD3
