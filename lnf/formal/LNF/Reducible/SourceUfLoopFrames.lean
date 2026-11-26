module

public import LNF.Reducible.SourceUfLoopReferences
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Native frames for the final helper tail. Container alias cases are left
    to composition with its proved original loop/count rollback outcomes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufAttributeAssign_attributeType {before after : OwnedHeap} {item address : Nat}
    {name : String} {value : Value} {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : ownedTreeAttributeAssign before item name value = some after) :
    ∃ next nextOrder, after.heap address = some (.attributes next nextOrder) := by
  by_cases same : address = item
  · subst address
    rw [treeAttributeAssign_result typed (ownedTreeAttributeAssign_heapRun run)]
    exact ⟨_,_,replaceObject_at _ _ _⟩
  · exact ⟨entries,order,(ufAttributeAssign_other same run).trans typed⟩

theorem sourceUfLoopRestore_namedFieldFrame {before after : OwnedHeap} {self address : Nat}
    {outer : List Value} {name : String} {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (nonParent : name ≠ "loopParent") (nonType : name ≠ "looptype") (nonCount : name ≠ "loopcounts")
    (nonWork : name ≠ "work") (nonSize : name ≠ "last_size")
    (run : SourceUfLoopRestoreRun self outer before after) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    obtain ⟨firstEntries,firstOrder,firstTyped⟩ := ufAttributeAssign_attributeType typed parentWrite
    obtain ⟨secondEntries,secondOrder,secondTyped⟩ := ufAttributeAssign_attributeType firstTyped typeWrite
    obtain ⟨thirdEntries,thirdOrder,thirdTyped⟩ := ufAttributeAssign_attributeType secondTyped countWrite
    have parentFrame := sourceShallowRestore_attributeFrame thirdTyped parentRestore
    have typeFrame := sourceShallowRestore_attributeFrame (parentFrame.trans thirdTyped) typeRestore
    have sliceFrame := arrayMutation_attributes _ _ (arraySliceAssign_mutation countsRestore) _ _ _
      (typeFrame.trans (parentFrame.trans thirdTyped))
    have middle : readAttribute sliced (.reference address) name = readAttribute countBound.heap (.reference address) name := by
      simp only [readAttribute,sliceFrame,typeFrame,parentFrame]
    exact (ufAttributeAssign_namedFieldFrame nonSize sizeWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonWork workWrite).trans (middle.trans
        ((ufAttributeAssign_namedFieldFrame nonCount countWrite).trans
          ((ufAttributeAssign_namedFieldFrame nonType typeWrite).trans (ufAttributeAssign_namedFieldFrame nonParent parentWrite)))))

theorem sourceUfLoopRestore_dictionaryFrame {before after : OwnedHeap} {self address : Nat}
    {outer : List Value} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {entries : Int → Option Value} {order : List Int}
    (outerValues : outer = ufInsertionTupleValues targets saved)
    (typed : before.heap address = some (.dictionary entries order))
    (nonParent : address ≠ targets.parents) (nonType : address ≠ targets.types)
    (run : SourceUfLoopRestoreRun self outer before after) : after.heap address = before.heap address := by
  subst outer
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have parentSame : parents = targets.parents := by simpa [ufInsertionTupleValues] using parentLocal.symm
    have typeSame : types = targets.types := by simpa [ufInsertionTupleValues] using typeLocal.symm
    subst parents types
    have first := ufAttributeAssign_dictionaryFrame typed parentWrite
    have second := ufAttributeAssign_dictionaryFrame (first.trans typed) typeWrite
    have third := ufAttributeAssign_dictionaryFrame (second.trans (first.trans typed)) countWrite
    have fourth := sourceUfShallowRestore_addressFrame nonParent parentRestore
    have fifth := sourceUfShallowRestore_addressFrame nonType typeRestore
    have current := fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed))))
    have sixth := arrayMutation_dictionary _ _ (arraySliceAssign_mutation countsRestore) _ _ _ current
    have seventh := ufAttributeAssign_dictionaryFrame (sixth.trans current) workWrite
    have eighth := ufAttributeAssign_dictionaryFrame (seventh.trans (sixth.trans current)) sizeWrite
    exact eighth.trans (seventh.trans (sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans first))))))

theorem sourceUfLoopRestore_arrayFrame {before after : OwnedHeap} {self address : Nat}
    {outer : List Value} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {values : List Value}
    (outerValues : outer = ufInsertionTupleValues targets saved)
    (typed : before.heap address = some (.array values)) (nonCount : address ≠ targets.counts)
    (run : SourceUfLoopRestoreRun self outer before after) : after.heap address = before.heap address := by
  subst outer
  cases run with
  | @restore parents parentSource types typeSource counts countSource work lastSize parentBound typeBound countBound parentRestored typeRestored workBound after sliced parentLocal parentSourceLocal typeLocal typeSourceLocal countLocal countSourceLocal workLocal sizeLocal parentWrite typeWrite countWrite parentRestore typeRestore countsRestore workWrite sizeWrite =>
    have countSame : counts = targets.counts := by simpa [ufInsertionTupleValues] using countLocal.symm
    subst counts
    have first := ufAttributeAssign_arrayFrame typed parentWrite
    have second := ufAttributeAssign_arrayFrame (first.trans typed) typeWrite
    have third := ufAttributeAssign_arrayFrame (second.trans (first.trans typed)) countWrite
    have fourth := sourceShallowRestore_arrayFrame (third.trans (second.trans (first.trans typed))) parentRestore
    have fifth := sourceShallowRestore_arrayFrame (fourth.trans (third.trans (second.trans (first.trans typed)))) typeRestore
    have sixth := ufArraySlice_other nonCount countsRestore
    have current := sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed)))))
    have seventh := ufAttributeAssign_arrayFrame current workWrite
    have eighth := ufAttributeAssign_arrayFrame (seventh.trans current) sizeWrite
    exact eighth.trans (seventh.trans (sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans first))))))

end LNF.Reducible.DfsD3
