import LNF.Reducible.SourceUfForeignHelperGraph
import LNF.Reducible.SourceUfRestorePairedRollback

/-! Actual fixed-vertex preamble binds the original membership flags; actual
failing fallback, cleanup and full helper recover original graph dictionaries
and integer memberships. Native set enumeration is not claimed unchanged. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem discard_graphRegistry {before after : OwnedHeap} {graph dictionary : Nat}
    {key value : Int} {had : Bool} (registry : GraphCellRegistry before graph)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) : GraphCellRegistry after graph := by
  cases run with
  | skip => exact registry
  | discard read call =>
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · simpa only [same] using registry
    · exact graphRegistry_set registry mutation

private theorem cleanup_graphRegistry {before after : OwnedHeap} {graph succ pred : Nat}
    {x y : Int} {hadSucc hadPred : Bool} (registry : GraphCellRegistry before graph)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) : GraphCellRegistry after graph := by
  cases run with
  | cleanup first second => exact discard_graphRegistry (discard_graphRegistry registry first) second

theorem sourceUfForeignFallbackReject_restoreHelper_graphRollback {before captured registered inserted probed dryAfter entered failed cleaned final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {childRows intervalRows : List UfSavedRow}
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    final.heap successors = before.heap successors ∧
    final.heap predecessors = before.heap predecessors ∧
    ∀ dictionary, (dictionary = successors ∨ dictionary = predecessors) → ∀ key cell,
      readSubscript before.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript final.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      nativeSetMembers final.heap cell = nativeSetMembers before.heap cell := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  have guards := sourceUfReject_fixedVertex_guardBinding succTyped predTyped xRead yRead predRead succRow predRow preamble
  cases preamble with
  | preamble capture successor predecessor registration =>
    have identity := guards.2.1
    subst registered
    have capturedFrame := sourceUfInsertionCapture_existingFrame capture
    have succFrame := capturedFrame _ _ succTyped
    have predFrame := capturedFrame _ _ predTyped
    have succRowFrame := capturedFrame _ _ succRow
    have predRowFrame := capturedFrame _ _ predRow
    have history := sourceUfInsertionCapture_history storage capture
    have capturedStorage : CallerGraphStorage captured targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
      ⟨(maintainedHistory_projection storage history).core,
        (maintainedHistory_projection storage history).graph,
        (maintainedHistory_projection (⟨storage.core,predRegistry⟩ : MaintainedBackendStorage before
          targets.tree targets.children targets.intervals targets.reverse predecessors)
          (sourceUfInsertionCapture_history ⟨storage.core,predRegistry⟩ capture)).graph⟩
    have currentX : readSubscript captured.heap (.reference successors) (.integer x) = some (.reference succCell) := by
      simpa only [readSubscript,succFrame] using xRead
    have currentPred : readSubscript captured.heap (.reference predecessors) (.integer y) = some (.reference predCell) := by
      simpa only [readSubscript,predFrame] using predRead
    have succFlag : hadSucc = true ↔ nativeSetMembers captured.heap succCell y := by
      rw [guards.2.2.1]
      simp [nativeSetMembers,nativeIntSetContains,succRowFrame.trans succRow,List.mem_map]
    have predFlag : hadPred = true ↔ nativeSetMembers captured.heap predCell x := by
      rw [guards.2.2.2]
      simp [nativeSetMembers,nativeIntSetContains,predRowFrame.trans predRow,List.mem_map]
    have capturedOwned := maintainedHistory_oldOwners storage history _ _ selfOwned
    have insertedOwned : inserted.owners self = some (.privateStorage token) := by
      simpa only [sourceCallerEdgeRun_owners edge] using capturedOwned
    have paired := sourceUfForeignFallbackReject_pairedGraphRollback capturedStorage currentX currentPred succFlag predFlag edge dfs capturedOwned dry fallbackWrite fallback cleanup
    have helper := sourceUfForeignFallbackReject_restoreHelper_graphFrame storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned
      forestOwned reads items capture registration edge dfs dry fallbackRead fallbackWrite costRead fallback cleanup run
    have afterDry := sourceUfForeignFallbackReject_graphRows (sourceCallerEdgeRun_storage capturedStorage edge) dfs insertedOwned dry fallbackWrite fallback
    have succRegistry := cleanup_graphRegistry afterDry.1 cleanup
    have predRegistryClean := cleanup_graphRegistry afterDry.2.1 cleanup
    obtain ⟨cleanSuccEntries,cleanSuccOrder,cleanSuccTyped⟩ := succRegistry.typed
    obtain ⟨cleanPredEntries,cleanPredOrder,cleanPredTyped⟩ := predRegistryClean.typed
    have helperSucc := helper.1 _ _ _ cleanSuccTyped (by simpa only [graphDictionaryRole] using succRegistry.owned)
    have helperPred := helper.1 _ _ _ cleanPredTyped (by simpa only [graphDictionaryRole] using predRegistryClean.owned)
    have finalSucc := helperSucc.trans (paired.1.trans succFrame)
    have finalPred := helperPred.trans (paired.2.1.trans predFrame)
    refine ⟨finalSucc,finalPred,?_⟩
    intro dictionary selected key cell read
    have originalRegistry : GraphCellRegistry before dictionary := by
      rcases selected with rfl | rfl
      · exact storage.graph
      · exact predRegistry
    have cleanRegistry : GraphCellRegistry cleaned dictionary := by
      rcases selected with rfl | rfl
      · exact succRegistry
      · exact predRegistryClean
    have capturedDictionary : captured.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact succFrame
      · exact predFrame
    have finalDictionary : final.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact finalSucc
      · exact finalPred
    have capturedRead : readSubscript captured.heap (.reference dictionary) (.integer key) = some (.reference cell) := by
      simpa only [readSubscript,capturedDictionary] using read
    have row := paired.2.2 dictionary selected key cell capturedRead
    obtain ⟨cleanCell,values,reference,owned,typed⟩ := cleanRegistry.cells key (.reference cell) row.1
    have same : cell = cleanCell := Value.reference.inj reference
    subst cleanCell
    have helperRow := helper.2.1 cell values typed
    obtain ⟨oldCell,oldValues,oldReference,oldOwned,oldTyped⟩ := originalRegistry.cells key (.reference cell) read
    have oldSame : cell = oldCell := Value.reference.inj oldReference
    subst oldCell
    have captureRow := capturedFrame _ _ oldTyped
    refine ⟨by simpa only [readSubscript,finalDictionary] using read,?_⟩
    have membersHelper : nativeSetMembers final.heap cell = nativeSetMembers cleaned.heap cell := by
      funext candidate
      simp only [nativeSetMembers,nativeIntSetContains,helperRow]
    have membersCapture : nativeSetMembers captured.heap cell = nativeSetMembers before.heap cell := by
      funext candidate
      simp only [nativeSetMembers,nativeIntSetContains,captureRow]
    exact membersHelper.trans (row.2.trans membersCapture)

end LNF.Reducible.DfsD3
