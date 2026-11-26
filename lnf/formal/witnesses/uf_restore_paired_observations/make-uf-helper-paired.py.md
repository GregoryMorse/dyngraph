from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfRejectRestoreGraph.lean').read_text();h=s[s.index('theorem sourceUfReject_restoreHelper_graphFrame'):s.index('    final.heap successors',s.index('theorem sourceUfReject_restoreHelper_graphFrame'))]
h=h.replace('sourceUfReject_restoreHelper_graphFrame','sourceUfReject_restoreHelper_pairedRollback')
h=h.replace('    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)\n','').replace('    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)\n','')
h=h.replace('    (edge :', '''    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge :''').replace('    {hadSucc hadPred : Bool}\n    (cleanup :','    (cleanup :')
private='''private theorem discard_graphRegistry {before after : OwnedHeap} {graph dictionary : Nat}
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

'''
body='''    final.heap successors = before.heap successors ∧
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
    have paired := sourceUfReject_pairedGraphRollback capturedStorage currentX currentPred succFlag predFlag edge dfs dry cleanup
    have helper := sourceUfReject_restoreHelper_graphFrame storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
      forestOwned reads items capture registration edge dfs dry cleanup lpOwned run
    have afterDry := sourceUfReject_graphRows_afterDryCall (sourceCallerEdgeRun_storage capturedStorage edge) dfs dry
    have succRegistry := cleanup_graphRegistry afterDry.1 cleanup
    have predRegistryClean := cleanup_graphRegistry afterDry.2.1 cleanup
    have finalSucc := helper.1.trans (paired.1.trans succFrame)
    have finalPred := helper.2.1.trans (paired.2.1.trans predFrame)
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
    have helperRow := helper.2.2.1 cell values typed
    obtain ⟨oldCell,oldValues,oldReference,oldOwned,oldTyped⟩ := originalRegistry.cells key (.reference cell) read
    have oldSame : cell = oldCell := Value.reference.inj oldReference
    subst oldCell
    have captureRow := capturedFrame _ _ oldTyped
    refine ⟨by simpa only [readSubscript,finalDictionary] using read,?_⟩
    have membersHelper : nativeSetMembers final.heap cell = nativeSetMembers cleaned.heap cell := by
      simp only [nativeSetMembers,nativeIntSetContains,helperRow]
    have membersCapture : nativeSetMembers captured.heap cell = nativeSetMembers before.heap cell := by
      simp only [nativeSetMembers,nativeIntSetContains,captureRow]
    exact membersHelper.trans (row.2.trans membersCapture)
'''
(f/'SourceUfRestorePairedRollback.lean').write_text('import LNF.Reducible.SourceUfRejectRestoreGraph\n\n/-! Original fixed-vertex preamble to paired graph rollback through the complete\nprepared helper. Native set enumeration is not claimed unchanged. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+private+h+body+'\nend LNF.Reducible.DfsD3\n')
