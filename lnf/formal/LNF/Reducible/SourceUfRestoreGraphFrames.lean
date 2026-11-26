module

public import LNF.Reducible.SourceUfRestoreSetFrames
import LNF.Reducible.SourceUfLoopDictionaries
import LNF.Reducible.SourceUfLoopFrames

public section

/-! Graph dictionary preservation through the literal complete helper. All
receiver and separation premises describe the helper entry, not its result. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem old_rows_dictionary {before after : OwnedHeap}
    {target oldRows savedRows address : Nat} {rows : List UfSavedRow}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (different : address ≠ target)
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore rows dictionary =>
    cases rows with
    | restore iteration keys loop =>
      have first := sourceUfSavedRowsRestoreLoop_dictionaryFrame typed loop
      exact (sourceUfShallowRestore_addressFrame different dictionary).trans first

private theorem old_rows_owners {before after : OwnedHeap}
    {target oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    after.owners = before.owners := by
  cases run with
  | restore rows dictionary =>
    cases rows with
    | restore iteration keys loop =>
      exact (sourceUfShallowRestore_owners dictionary).trans (sourceUfSavedRowsRestoreLoop_owners loop)

theorem sourceUfInsertionRestore_graphDictionaryFrame
    {before after : OwnedHeap} {self address : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {childRows intervalRows : List UfSavedRow}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some (.privateStorage 5))
    (tupleTyped : before.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)))
    (registry : TreeFieldRegistry before targets.tree)
    (childRead : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children))
    (forestRead : readAttribute before.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (targetOwners : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
        targets.parents, targets.types] → before.owners target ≠ some (.privateStorage 5))
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows before after) :
    after.heap address = before.heap address := by
  have nonTarget : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
      targets.parents, targets.types] → address ≠ target := by
    intro target member same
    exact targetOwners target member (same ▸ owned)
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState slicedState childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have outerValues : outer = ufInsertionTupleValues targets saved := by
      cases outerUnpack with
      | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans tupleTyped))
    simp only [outerValues,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq,Value.reference.injEq] at treeLocal intsLocal revLocal snapLocal childLocal intervalLocal
    subst_vars
    have prefixFrame := sourceUfRestorePrefix_dictionaryFrame typed prefixRun
    have prefixOwners := sourceUfScalarWrites_owners (sourceUfPrefix_scalarWrites prefixRun)
    have prefixRegistry := sourceUfScalarWrites_treeRegistry registry (sourceUfPrefix_scalarWrites prefixRun)
    have prefixChild := (sourceUfPrefix_namedFieldFrame (address := targets.tree)
      (name := "succ") (by decide) (by decide) (by decide) prefixRun).trans childRead
    have prefixForest := (sourceUfPrefix_namedFieldFrame (address := targets.lp)
      (name := "djs_forest") (by decide) (by decide) (by decide) prefixRun).trans forestRead
    obtain ⟨treeAttrs,treeOrder,treeTyped⟩ := prefixRegistry.attributes
    obtain ⟨currentLpAttrs,currentLpOrder,currentLpTyped⟩ := ufReadAttribute_beforeType prefixForest
    cases childSlices with
    | restore iteration keys slices =>
      have sliced := sourceUfSavedRowsRestoreLoop_dictionaryFrame (prefixFrame.trans typed) slices
      have sliceOwners := sourceUfSavedRowsRestoreLoop_owners slices
      have treeSlice := sourceUfSavedRowsRestoreLoop_attributeFrame treeTyped slices
      have lpSlice := sourceUfSavedRowsRestoreLoop_attributeFrame currentLpTyped slices
      have targetSame : childTarget = targets.children := by
        have field := childField
        simp only [readAttribute,treeSlice] at field
        exact Value.reference.inj (Option.some.inj (field.symm.trans prefixChild))
      subst_vars
      have child := sourceUfShallowRestore_addressFrame (nonTarget targets.children (by simp)) childDictionary
      have slicedRegistry := sourceUfSavedRowsRestoreLoop_treeRegistry prefixRegistry slices
      obtain ⟨slicedAttrs,slicedOrder,slicedTyped⟩ := slicedRegistry.attributes
      have childTree := sourceShallowRestore_attributeFrame slicedTyped childDictionary
      have childOwners := sourceUfShallowRestore_owners childDictionary
      have childRegistry := treeFieldRegistry_heapFrame slicedRegistry childTree
      have childRegistryActual : TreeFieldRegistry childState targets.tree := by
        have stateEqual : (⟨childState.heap,slicedState.owners⟩ : OwnedHeap) = childState := by
          cases childState
          simp_all only
        exact stateEqual ▸ childRegistry
      have ownedChild : _ := owned
      rw [← prefixOwners, ← sliceOwners, ← childOwners] at ownedChild
      have inter := (sourceUfInterleave_privateFrame childRegistryActual interleave) address 5 ownedChild
      have interval := old_rows_dictionary
        (inter.1.trans (child.trans (sliced.trans (prefixFrame.trans typed))))
        (nonTarget targets.intervals (by simp)) intervalRestore
      have reverse := sourceUfShallowRestore_addressFrame (nonTarget targets.reverse (by simp)) reverseRestore
      have preForest := reverse.trans (interval.trans (inter.1.trans (child.trans (sliced.trans prefixFrame))))
      have ownersToForest := (sourceUfShallowRestore_owners reverseRestore).trans
        ((old_rows_owners intervalRestore).trans ((sourceUfInterleave_owners interleave).trans
          (childOwners.trans (sliceOwners.trans prefixOwners))))
      have lpChild := sourceShallowRestore_attributeFrame (lpSlice.trans currentLpTyped) childDictionary
      have lpInter := sourceUfInterleave_attributeFrame (lpChild.trans (lpSlice.trans currentLpTyped)) interleave
      have lpInterval := sourceUfOldRowsRestore_attributeFrame
        (lpInter.trans (lpChild.trans (lpSlice.trans currentLpTyped))) intervalRestore
      have lpReverse := sourceShallowRestore_attributeFrame
        (lpInterval.trans (lpInter.trans (lpChild.trans (lpSlice.trans currentLpTyped)))) reverseRestore
      have forestAtEntry : readAttribute reverseState.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
        simpa only [readAttribute,lpReverse,lpInterval,lpInter,lpChild,lpSlice] using prefixForest
      have forestFrame : forestAfter.heap address = reverseState.heap address := by
        cases forestRun with
        | @restore lp forest source list bound restored final lpLocal forestLocal linksLocal lpWrite actualForest forestRestore linksRestore =>
          have lpSame : lp = targets.lp := by simpa [ufInsertionTupleValues] using lpLocal.symm
          subst_vars
          have preserved := (ufAttributeAssign_namedFieldFrame (by decide : "djs_forest" ≠ "lp") lpWrite).trans forestAtEntry
          have forestSame := Option.some.inj ((sourceUfForest_readField actualForest).symm.trans preserved)
          have forestSame' := Value.reference.inj forestSame
          subst_vars
          exact sourceUfForestSuffix_dictionaryFrame (preForest.trans typed)
            (by simpa only [ownersToForest] using owned)
            (by simpa only [ownersToForest] using forestOwned) (by decide)
            lpWrite forestRestore linksRestore
      exact (sourceUfLoopRestore_dictionaryFrame rfl (forestFrame.trans (preForest.trans typed))
        (nonTarget targets.parents (by simp)) (nonTarget targets.types (by simp)) loopRun).trans
        (forestFrame.trans preForest)

end LNF.Reducible.DfsD3
