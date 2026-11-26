module

public import LNF.Reducible.SourceUfHelperReferences

public section

/-! Arbitrary excluded fields and optional absence at actual helper exit.
An original succ pointer supplies native attributes even for an absent field. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfCapture_restore_namedFieldFrame
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self address target : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {name : String}
    (anchor : readAttribute before.heap (.reference address) "succ" = some (.reference target))
    (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonTree : name ≠ "dfs_tree") (nonIntervals : name ≠ "dfs_int") (nonReverse : name ≠ "dfs_revint")
    (nonLp : name ≠ "lp") (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType anchor
  have capturedFrame := sourceUfInsertionCapture_existingFrame capture _ _ typed
  have capturedAnchor : readAttribute captured.heap (.reference address) "succ" = some (.reference target) := by
    simpa only [readAttribute,capturedFrame] using anchor
  have probeAnchor := (sourceUfOperations_namedFieldFrame (address := address) (name := "succ")
    (by decide) (by decide) operations).trans capturedAnchor
  have prefixAnchor := (sourceUfPrefix_namedFieldFrame (address := address) (name := "succ")
    (by decide) (by decide) (by decide) prefixRun).trans probeAnchor
  have probeFrame := sourceUfOperations_namedFieldFrame (address := address) nonParent nonRank operations
  have prefixFrame := sourceUfPrefix_namedFieldFrame (address := address) nonTree nonIntervals nonReverse prefixRun
  have capturedRead : readAttribute captured.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
    simp only [readAttribute,capturedFrame]
  have prefixRead := prefixFrame.trans (probeFrame.trans capturedRead)
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixAnchor
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have atForest : readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixRead
  have afterAnchor : readAttribute after.heap (.reference address) "succ" = some (.reference target) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixAnchor
  have afterTyped := reverseFrame.trans (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped)))
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
    have lpFrame := ufAttributeAssign_namedFieldFrame (address := address) nonLp lpWrite
    obtain ⟨boundEntries,boundOrder,boundTyped⟩ := ufAttributeAssign_attributeType afterTyped lpWrite
    have forestFrame := sourceShallowRestore_attributeFrame boundTyped forestRestore
    have middle : readAttribute restored.heap (.reference address) name = readAttribute after.heap (.reference address) name := by
      simpa only [readAttribute,forestFrame] using lpFrame
    have linksFrame : readAttribute forestAfter.heap (.reference address) name = readAttribute restored.heap (.reference address) name := by
      cases linksRestore with
      | restore iteration loop => exact sourceUfRestoreValuesLoop_namedFieldFrame nonParent nonRank loop
    have atLoop := linksFrame.trans (middle.trans atForest)
    have loopAnchor := sourceUfForestSuffix_pointerFrame afterAnchor (by decide) (by decide) (by decide)
      lpWrite forestRestore linksRestore
    obtain ⟨loopEntries,loopOrder,loopTyped⟩ := ufReadAttribute_beforeType loopAnchor
    exact (sourceUfLoopRestore_namedFieldFrame loopTyped nonLoopParent nonType nonCount nonWork nonSize loopRun).trans atLoop

theorem sourceUfInsertionRestore_depthMode
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self address target : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {mode : Bool}
    (childField : readAttribute before.heap (.reference address) "succ" = some (.reference target))
    (depthRead : readAttribute before.heap (.reference address) "use_depth" = some (.boolean mode))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) "use_depth" = some (.boolean mode) ∧
    (readAttribute before.heap (.reference address) "level" = none →
      readAttribute final.heap (.reference address) "level" = none) := by
  have depthFrame := sourceUfCapture_restore_namedFieldFrame (name := "use_depth") childField
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    capture operations prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun
  have levelFrame := sourceUfCapture_restore_namedFieldFrame (name := "level") childField
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    capture operations prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun
  exact ⟨depthFrame.trans depthRead,fun absent => levelFrame.trans absent⟩

end LNF.Reducible.DfsD3
