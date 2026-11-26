module

public import LNF.Reducible.SourceUfOuterSavedMemory
import LNF.Reducible.SourceUfCaptureSavedMemory
import LNF.Reducible.SourceUfChildRestoreEntry
public import LNF.Reducible.SourceUfInsertionValues
public import LNF.Reducible.SourceUfOldRowsRestore
import LNF.Reducible.SourceUfRestoreEntryMemory
public import LNF.Reducible.SourceUfRestoreInterleave
import LNF.Reducible.SourceUfReverseRows
import LNF.Reducible.SourceUfTwoRows

public section

/-! Protect the literal forest, link-list, link-row and outer-tuple inputs
    through actual UF/prefix and complete DFS restores. No protected-input
    or desired after-state certificate is supplied by the caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufInsertionOuterSavedMemory_privateFrame {before after : OwnedHeap}
    {saved : UfInsertionSaved} {links : List UfSavedLink}
    (memory : UfInsertionOuterSavedMemory before saved links) (frame : PrivateStorageFrame before after) :
    UfInsertionOuterSavedMemory after saved links :=
  ⟨(frame _ 30 memory.forest).2.trans memory.forest,
    (frame _ 90 memory.linksOwned).2.trans memory.linksOwned,
    fun link member => (frame _ 91 (memory.rows link member)).2.trans (memory.rows link member),
    (frame _ 30 memory.parents).2.trans memory.parents,
    (frame _ 30 memory.types).2.trans memory.types,
    (frame _ 31 memory.counts).2.trans memory.counts,
    (frame _ 92 memory.tuple).2.trans memory.tuple⟩

theorem sourceUfInsertionRestore_forestInputs
    {before captured probe prefixState childState interState rowState after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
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
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    after.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory after saved links := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have memory := sourceUfInsertionCapture_outerSavedMemory storage capture
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have prefixMemory : UfInsertionOuterSavedMemory prefixState saved links := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [entry.2.2] using memory.forest
    · simpa only [entry.2.2] using memory.linksOwned
    · intro link member; simpa only [entry.2.2] using memory.rows link member
    · simpa only [entry.2.2] using memory.parents
    · simpa only [entry.2.2] using memory.types
    · simpa only [entry.2.2] using memory.counts
    · simpa only [entry.2.2] using memory.tuple
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwnersPrefix : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    simpa only [entry.2.2] using childOwnersCaptured
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childTargetPrefix : prefixState.owners targets.children = some .childDictionary := by
    simpa only [entry.2.2] using childTargetCaptured
  have childFrame := sourceUfOldRowsRestore_entryFrame entry.1 childOwnersPrefix (by intro key token; simp)
    childTargetPrefix (by intro token; simp) childRestore
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseOwnerCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalTarget : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnerCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalOwners (by intro key token; simp)
    intervalTarget (by intro token; simp) intervalRestore
  have rowOwners : rowState.owners = captured.owners := intervalFrame.2.2.trans (interOwners.trans childMemory.2.2.1)
  have reverseTarget : rowState.owners targets.reverse = some .reverseDictionary := by
    simpa only [rowOwners] using reverseOwnerCaptured
  have reverseFrame := sourceShallowRestore_privateFrame reverseTarget (by intro token; simp) reverseRestore
  have frame := privateStorageFrame_trans childFrame.1
    (privateStorageFrame_trans interFrame (privateStorageFrame_trans intervalFrame.1 reverseFrame))
  have forestProbe := sourceUfOperations_dictionaryFrame contents.forest operations
  have forestPrefix := sourceUfRestorePrefix_dictionaryFrame (forestProbe.trans contents.forest) prefixRun
  have listProbe := sourceUfOperations_arrayFrame linkData.2.1 operations
  have listPrefix := sourceUfRestorePrefix_arrayFrame (listProbe.trans linkData.2.1) prefixRun
  have tupleTyped := sourceUfInsertionCapture_tuple capture
  have tupleProbe := sourceUfOperations_arrayFrame tupleTyped operations
  have tuplePrefix := sourceUfRestorePrefix_arrayFrame (tupleProbe.trans tupleTyped) prefixRun
  refine ⟨(frame _ 30 prefixMemory.forest).1.trans (forestPrefix.trans (forestProbe.trans contents.forest)),
    (frame _ 90 prefixMemory.linksOwned).1.trans (listPrefix.trans (listProbe.trans linkData.2.1)),?_,
    (frame _ 92 prefixMemory.tuple).1.trans (tuplePrefix.trans (tupleProbe.trans tupleTyped)),
    ufInsertionOuterSavedMemory_privateFrame prefixMemory frame⟩
  intro link member
  have typed := linkData.2.2.1 link member
  have probeFrame := sourceUfOperations_arrayFrame typed operations
  have prefixFrame := sourceUfRestorePrefix_arrayFrame (probeFrame.trans typed) prefixRun
  exact (frame _ 91 (prefixMemory.rows link member)).1.trans (prefixFrame.trans (probeFrame.trans typed))

end LNF.Reducible.DfsD3
