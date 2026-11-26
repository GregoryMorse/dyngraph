module

public import LNF.Reducible.SourceUfDryCallLoopInputs
public import LNF.Reducible.SourceUfLoopCounts
import LNF.Reducible.SourceUfLoopDictionaries
import LNF.Reducible.SourceUfLoopReferences

public section

/-! Final loop dictionaries, counts, scheduler and references after the actual
capture/registration/edge/DFS/dry-call and source-ordered restore phases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryCall_restoreLoop_state {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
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
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    {forestAfter : OwnedHeap}
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    {final : OwnedHeap}
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    final.heap targets.parents = before.heap targets.parents ∧
    final.heap targets.types = before.heap targets.types ∧
    final.heap targets.counts = before.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute final.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute final.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute final.heap (.reference self) "loopcounts" = some (.reference targets.counts) := by
  have inputs := sourceUfDryCall_restoreForest_loopInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun
  have fresh := sourceUfInsertionCapture_loopDictionariesFresh capture
  have parentSeparate : saved.parentValues ≠ targets.parents := by
    intro same
    rw [same,reads.parents] at fresh
    cases fresh.1
  have typeParentSeparate : saved.typeValues ≠ targets.parents := by
    intro same
    rw [same,reads.parents] at fresh
    cases fresh.2
  have typeSeparate : saved.typeValues ≠ targets.types := by
    intro same
    rw [same,reads.types] at fresh
    cases fresh.2
  have originalAlias : targets.parents = targets.types →
      Object.dictionary data.parents data.parentOrder = .dictionary data.types data.typeOrder := by
    intro same
    exact Option.some.inj (reads.parents.symm.trans (by rw [same]; exact reads.types))
  have savedInputs := sourceUfCaller_registrationDfsDryCall_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans savedInputs.2.2.2.2.1))
  have dictionaries := sourceUfLoopRestore_dictionaries outerValues inputs.1 inputs.2.1
    parentSeparate typeParentSeparate typeSeparate originalAlias loopRun
  have counts := sourceUfLoopRestore_countsAndSchedule outerValues inputs.2.2.1 loopRun
  have references := sourceUfLoopRestore_references outerValues loopRun
  exact ⟨dictionaries.1.trans reads.parents.symm,dictionaries.2.trans reads.types.symm,
    counts.1.trans reads.counts.symm,counts.2.1,counts.2.2,references⟩

end LNF.Reducible.DfsD3
