module

public import LNF.Reducible.SourceUfLoopDictionaries

public section

/-! Literal final reference assignments and named observation frames. Actual
    outer unpack binds every local; field preservation permits receiver alias. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfLoopRestore_pointerFrame {before after : OwnedHeap} {self address target : Nat}
    {outer : List Value} {name : String}
    (field : readAttribute before.heap (.reference address) name = some (.reference target))
    (nonParent : name ≠ "loopParent") (nonType : name ≠ "looptype") (nonCount : name ≠ "loopcounts")
    (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (run : SourceUfLoopRestoreRun self outer before after) :
    readAttribute after.heap (.reference address) name = some (.reference target) := by
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have first := (ufAttributeAssign_namedFieldFrame nonParent parentWrite).trans field
    have second := (ufAttributeAssign_namedFieldFrame nonType typeWrite).trans first
    have third := (ufAttributeAssign_namedFieldFrame nonCount countWrite).trans second
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType third
    have parentFrame := sourceShallowRestore_attributeFrame typed parentRestore
    have typeFrame := sourceShallowRestore_attributeFrame (parentFrame.trans typed) typeRestore
    have sliceFrame := arrayMutation_attributes _ _ (arraySliceAssign_mutation countsRestore) _ _ _
      (typeFrame.trans (parentFrame.trans typed))
    have atSlice : readAttribute sliced (.reference address) name = some (.reference target) := by
      simpa only [readAttribute,sliceFrame,typeFrame,parentFrame] using third
    exact (ufAttributeAssign_namedFieldFrame nonSize sizeWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonWork workWrite).trans atSlice)

theorem sourceUfLoopRestore_references {before after : OwnedHeap} {self : Nat}
    {outer : List Value} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    (outerValues : outer = ufInsertionTupleValues targets saved)
    (run : SourceUfLoopRestoreRun self outer before after) :
    readAttribute after.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute after.heap (.reference self) "loopcounts" = some (.reference targets.counts) := by
  subst outer
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have parentSame : parents = targets.parents := by simpa [ufInsertionTupleValues] using parentLocal.symm
    have typeSame : types = targets.types := by simpa [ufInsertionTupleValues] using typeLocal.symm
    have countSame : counts = targets.counts := by simpa [ufInsertionTupleValues] using countLocal.symm
    subst parents types counts
    have parentField : readAttribute parentBound.heap (.reference self) "loopParent" = some (.reference targets.parents) := by
      rw [ufAttributeAssign_read parentWrite "loopParent"]
      simp only [ite_true]
    have typeField : readAttribute typeBound.heap (.reference self) "looptype" = some (.reference targets.types) := by
      rw [ufAttributeAssign_read typeWrite "looptype"]
      simp only [ite_true]
    have countField : readAttribute countBound.heap (.reference self) "loopcounts" = some (.reference targets.counts) := by
      rw [ufAttributeAssign_read countWrite "loopcounts"]
      simp only [ite_true]
    have parentAtCount := (ufAttributeAssign_namedFieldFrame (by decide : "loopParent" ≠ "loopcounts") countWrite).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "loopParent" ≠ "looptype") typeWrite).trans parentField)
    have typeAtCount := (ufAttributeAssign_namedFieldFrame (by decide : "looptype" ≠ "loopcounts") countWrite).trans typeField
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType countField
    have parentFrame := sourceShallowRestore_attributeFrame typed parentRestore
    have typeFrame := sourceShallowRestore_attributeFrame (parentFrame.trans typed) typeRestore
    have sliceFrame := arrayMutation_attributes _ _ (arraySliceAssign_mutation countsRestore) _ _ _
      (typeFrame.trans (parentFrame.trans typed))
    have frame : ∀ name, readAttribute sliced (.reference self) name = readAttribute countBound.heap (.reference self) name := by
      intro name
      simp only [readAttribute,sliceFrame,typeFrame,parentFrame]
    have finalField : ∀ name, name ≠ "work" → name ≠ "last_size" →
        readAttribute after.heap (.reference self) name = readAttribute countBound.heap (.reference self) name := by
      intro name nonWork nonSize
      exact (ufAttributeAssign_namedFieldFrame nonSize sizeWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonWork workWrite).trans (frame name))
    exact ⟨(finalField "loopParent" (by decide) (by decide)).trans parentAtCount,
      (finalField "looptype" (by decide) (by decide)).trans typeAtCount,
      (finalField "loopcounts" (by decide) (by decide)).trans countField⟩

theorem sourceUfCapture_operations_restoreLoop_references {before captured probe restoreBefore after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {outer : List Value}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (run : SourceUfLoopRestoreRun self outer restoreBefore after) :
    readAttribute after.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute after.heap (.reference self) "loopcounts" = some (.reference targets.counts) := by
  have tupleCaptured := sourceUfInsertionCapture_tuple capture
  have tupleProbe := (sourceUfOperations_arrayFrame tupleCaptured operations).trans tupleCaptured
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleProbe))
  exact sourceUfLoopRestore_references outerValues run

end LNF.Reducible.DfsD3
