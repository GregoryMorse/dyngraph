module

public import LNF.Reducible.SourceUfItemOrder

public section

/-! Order and every other field of an original item through the complete helper.
Original item/self separation is an ordinary BEFORE constructor obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfLoopRestore_attributeOther {before after : OwnedHeap} {self address : Nat}
    {outer : List Value} {fields : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes fields order)) (different : address ≠ self)
    (run : SourceUfLoopRestoreRun self outer before after) : after.heap address = before.heap address := by
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have first := ufAttributeAssign_other different parentWrite
    have second := ufAttributeAssign_other different typeWrite
    have third := ufAttributeAssign_other different countWrite
    have fourth := sourceShallowRestore_attributeFrame (third.trans (second.trans (first.trans typed))) parentRestore
    have fifth := sourceShallowRestore_attributeFrame (fourth.trans (third.trans (second.trans (first.trans typed)))) typeRestore
    have sixth := arrayMutation_attributes _ _ (arraySliceAssign_mutation countsRestore) _ _ _
      (fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed)))))
    have seventh := ufAttributeAssign_other different workWrite
    have eighth := ufAttributeAssign_other different sizeWrite
    exact eighth.trans (seventh.trans (sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans first))))))

theorem sourceUfCapture_restore_itemFrame
    {before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap}
    {self item : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {childRows intervalRows : List UfSavedRow} {outer : List Value} {order : List String}
    (shape : UfItemAttributeShape before.heap item order) (different : item ≠ self)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter)
    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
    UfItemAttributeShape final.heap item order ∧
    (∀ name, name ≠ "parent" → name ≠ "rank" →
      readAttribute final.heap (.reference item) name = readAttribute before.heap (.reference item) name) := by
  obtain ⟨fields,typed,parentPresent,rankPresent⟩ := shape
  have capturedFrame := sourceUfInsertionCapture_existingFrame capture _ _ typed
  have capturedShape : UfItemAttributeShape captured.heap item order :=
    ⟨fields,capturedFrame.trans typed,parentPresent,rankPresent⟩
  have probeShape := sourceUfOperations_itemShape capturedShape operations
  obtain ⟨probeFields,probeTyped,probeParent,probeRank⟩ := probeShape
  have prefixFrame : prefixState.heap item = probe.heap item := by
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      exact (ufAttributeAssign_other different reverseWrite).trans
        ((ufAttributeAssign_other different intervalWrite).trans (ufAttributeAssign_other different treeWrite))
  have prefixTyped := prefixFrame.trans probeTyped
  have childFrame := sourceUfOldRowsRestore_attributeFrame prefixTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans prefixTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans prefixTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans prefixTyped))) reverseRestore
  have afterTyped := reverseFrame.trans (intervalFrame.trans (interFrame.trans (childFrame.trans prefixTyped)))
  have afterShape : UfItemAttributeShape after.heap item order := ⟨probeFields,afterTyped,probeParent,probeRank⟩
  have afterFields : ∀ name, name ≠ "parent" → name ≠ "rank" →
      readAttribute after.heap (.reference item) name = readAttribute before.heap (.reference item) name := by
    intro name nonParent nonRank
    have ufFrame := sourceUfOperations_namedFieldFrame (address := item) nonParent nonRank operations
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame,prefixFrame,capturedFrame] using ufFrame
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
    have lpFrame := ufAttributeAssign_other different lpWrite
    have dictFrame := sourceShallowRestore_attributeFrame (lpFrame.trans afterTyped) forestRestore
    have restoredShape : UfItemAttributeShape restored.heap item order :=
      ⟨probeFields,dictFrame.trans (lpFrame.trans afterTyped),probeParent,probeRank⟩
    have forestShape : UfItemAttributeShape forestAfter.heap item order := by
      cases linksRestore with
      | restore iteration loop => exact sourceUfRestoreValuesLoop_itemShape restoredShape loop
    obtain ⟨forestFields,forestTyped,forestParent,forestRank⟩ := forestShape
    have tailFrame := sourceUfLoopRestore_attributeOther forestTyped different loopRun
    refine ⟨⟨forestFields,tailFrame.trans forestTyped,forestParent,forestRank⟩,?_⟩
    intro name nonParent nonRank
    have linksFrame : readAttribute forestAfter.heap (.reference item) name = readAttribute restored.heap (.reference item) name := by
      cases linksRestore with
      | restore iteration loop => exact sourceUfRestoreValuesLoop_namedFieldFrame nonParent nonRank loop
    have fieldsAtRestored : readAttribute restored.heap (.reference item) name = readAttribute after.heap (.reference item) name := by
      simp only [readAttribute,dictFrame,lpFrame]
    have fieldsFinal : readAttribute final.heap (.reference item) name = readAttribute forestAfter.heap (.reference item) name := by
      simp only [readAttribute,tailFrame]
    exact fieldsFinal.trans (linksFrame.trans (fieldsAtRestored.trans (afterFields name nonParent nonRank)))

end LNF.Reducible.DfsD3
