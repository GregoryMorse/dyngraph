from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryRejectPrefix.lean').read_text();p=s[s.index('private theorem caller_storage'):s.index('\n\ntheorem sourceUfDryReject_restorePrefix_savedInputs')]
p=p.replace('caller_storage','caller_storage_graph')
# Keep original helper exact; its ordinary reads/item hypotheses are already supplied below.
h=s[s.index('theorem sourceUfDryReject_restorePrefix_storage'):s.index('    (prefixRun :',s.index('theorem sourceUfDryReject_restorePrefix_storage'))]
h=h.replace('sourceUfDryReject_restorePrefix_storage','sourceUfReject_restoreHelper_graphFrame').replace(' probed dryAfter cleaned after : OwnedHeap',' probed dryAfter cleaned final : OwnedHeap')
body='''    {childRows intervalRows : List UfSavedRow}
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    final.heap successors = cleaned.heap successors ∧
    final.heap predecessors = cleaned.heap predecessors ∧
    (∀ address values, cleaned.heap address = some (.set values) →
      final.heap address = cleaned.heap address) ∧ final.owners = cleaned.owners := by
  have history := sourceUfInsertionCapture_history storage capture
  have oldOwners := maintainedHistory_oldOwners storage history
  have insertedStorage := sourceUfReject_insertedStorage storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned capture registration edge
  have caller := caller_storage_graph storage predRegistry parentOwned typeOwned selfOwned parentAllowed
    typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned
    reads items capture registration edge dfs
  have dryStorage := sourceUfDryCall_storage caller.1.core.live caller.1.core.fields dry
  have cleanupFrames := sourceUfRejectGraphCleanup_frames cleanup
  have currentOwners : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanupFrames.1]
    exact dryStorage.2.2 _ _ (caller.2 _ _ (oldOwners _ _ owned))
  have cleanRegistry := cleanup_registry dryStorage.2.1 cleanup
  have inputs := sourceUfCaller_dryRejectCleanup_savedInputs storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different forestOwned reads items capture registration edge dfs dry cleanup
  have treeFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different lpOwned forestOwned reads items capture registration edge dfs
  have originalChild : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    cases capture with
    | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField
  have atProbeChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,treeFrame] using originalChild
  have atDryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") atProbeChild dry
  have cleanField : ∀ address name value,
      readAttribute dryAfter.heap (.reference address) name = some value →
      readAttribute cleaned.heap (.reference address) name = some value := by
    intro address name value field
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType field
    have frame := cleanupFrames.2 _ _ typed (by trivial)
    simpa only [readAttribute,frame] using field
  have childRead := cleanField _ _ _ atDryChild
  have atProbeForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned
    typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
    lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have forestRead := cleanField _ _ _ (sourceUfDryCall_namedField
    (by decide : "djs_forest" ≠ "parent") atProbeForest dry)
  have targetOwners : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
      targets.parents, targets.types] → cleaned.owners target ≠ some (.privateStorage 5) := by
    have childOwner := currentOwners _ _ (childRegistry_dictionaryOwned storage.core.children)
    obtain ⟨clock⟩ := storage.core.clock
    have intSame := Value.reference.inj clock.intervalReference
    have revSame := Value.reference.inj clock.reverseReference
    have intOwner := currentOwners _ _ clock.intervalOwned
    have revOwner := currentOwners _ _ clock.reverseOwned
    have parOwner := currentOwners _ _ parentOwned
    have typeOwner := currentOwners _ _ typeOwned
    intro target member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · simp [childOwner]
    · simpa only [intSame,intOwner] using (by decide : (some StorageRole.intervalDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · simpa only [revSame,revOwner] using (by decide : (some StorageRole.reverseDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · rw [parOwner]
      cases parentAllowed <;> simp_all
    · rw [typeOwner]
      cases typeAllowed <;> simp_all
  have graph := sourceUfReject_graphRows_afterDryCall insertedStorage dfs dry
  have frame : ∀ dictionary, GraphCellRegistry dryAfter dictionary →
      final.heap dictionary = cleaned.heap dictionary := by
    intro dictionary registry
    obtain ⟨entries,order,typed⟩ := registry.typed
    have cleanHeap := cleanupFrames.2 _ _ typed (by trivial)
    have cleanOwned : cleaned.owners dictionary = some (.privateStorage 5) := by
      simpa only [cleanupFrames.1,graphDictionaryRole] using registry.owned
    exact sourceUfInsertionRestore_graphDictionaryFrame (cleanHeap.trans typed) cleanOwned
      inputs.2.2.2.2.1 cleanRegistry childRead forestRead (currentOwners _ _ forestOwned) targetOwners run
  exact ⟨frame _ graph.1,frame _ graph.2.1,
    fun address values typed => sourceUfInsertionRestore_setFrame typed run,
    sourceUfInsertionRestore_owners run⟩
'''
cleanup='''private theorem discard_registry {before after : OwnedHeap} {tree dictionary : Nat}
    {key value : Int} {had : Bool} (registry : TreeFieldRegistry before tree)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) : TreeFieldRegistry after tree := by
  cases run with
  | skip => exact registry
  | discard read call =>
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · simpa only [same] using registry
    · exact (treeFieldRegistry_set registry mutation).1

private theorem cleanup_registry {before after : OwnedHeap} {tree succ pred : Nat}
    {x y : Int} {hadSucc hadPred : Bool} (registry : TreeFieldRegistry before tree)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) : TreeFieldRegistry after tree := by
  cases run with
  | cleanup first second => exact discard_registry (discard_registry registry first) second

'''
(f/'SourceUfRejectRestoreGraph.lean').write_text('import LNF.Reducible.SourceUfRestoreGraphFrames\n\n/-! Derive the complete helper graph frame from ORIGINAL caller storage and\nactual capture/registration/DFS/dry/cleanup, without supplied AFTER domains. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+cleanup+p+'\n\n'+h+body+'\nend LNF.Reducible.DfsD3\n')
