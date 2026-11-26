module

public import LNF.Reducible.SourceUfLoopForestLinks

public section

/-! Literal helper-exit DFS and forest receiver binding. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDfsForestLoop_pointerFrame
    {prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self address target : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {name : String}
    (field : readAttribute prefixState.heap (.reference address) name = some (.reference target))
    (nonLp : name ≠ "lp") (nonParent : name ≠ "parent") (nonRank : name ≠ "rank")
    (nonLoopParent : name ≠ "loopParent") (nonType : name ≠ "looptype")
    (nonCount : name ≠ "loopcounts") (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference address) name = some (.reference target) := by
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType field
  have childFrame := sourceUfOldRowsRestore_attributeFrame typed childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans typed) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans typed)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans typed))) reverseRestore
  have atForest : readAttribute after.heap (.reference address) name = some (.reference target) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using field
  have atLoop : readAttribute forestAfter.heap (.reference address) name = some (.reference target) := by
    cases forestRun with
    | restore lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
      exact sourceUfForestSuffix_pointerFrame atForest nonLp nonParent nonRank lpWrite forestRestore linksRestore
  exact sourceUfLoopRestore_pointerFrame atLoop nonLoopParent nonType nonCount nonWork nonSize loopRun

theorem sourceUfInsertionRestore_dfsReferences
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have references := sourceUfInsertionRestore_prefixOldReferences capture operations prefixRun
  exact ⟨sourceUfDfsForestLoop_pointerFrame references.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun,
    sourceUfDfsForestLoop_pointerFrame references.2.1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun,
    sourceUfDfsForestLoop_pointerFrame references.2.2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      childRestore interleave intervalRestore reverseRestore forestRun loopRun⟩

theorem sourceUfInsertionRestore_forestReference
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value}
    {attrs : String → Option Value} {order : List String}
    (lpTyped : before.heap targets.lp = some (.attributes attrs order))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    readAttribute final.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have original := sourceUfInsertionCapture_forestField lpTyped capture
  exact sourceUfCapture_restore_pointerFrame original (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    capture operations prefixRun childRestore interleave intervalRestore reverseRestore forestRun loopRun

end LNF.Reducible.DfsD3
