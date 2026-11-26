import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallLoopState.lean').read_text();b=old[old.index('theorem sourceUfDryCall_restoreLoop_state'):];sig=b[:b.index(' :\n    final.heap')]
base=sig[:sig.index('    {outer : List Value}')].replace(' prefixState : OwnedHeap',' : OwnedHeap').replace('sourceUfDryCall_restoreLoop_state','sourceUfDryCall_restoreHelper_observations')
selections=sig[sig.index('    {childRows intervalRows :'):sig.index('    (childRestore :')]
selections=selections.replace(' {childState interState rowState after : OwnedHeap}','')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
caller=args+' lpOwned forestOwned reads items capture registration edge dfs'
full=caller+' dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun loopRun'
loop=(f/'SourceUfDryCallLoopFields.lean').read_text();loop=loop[loop.index('theorem sourceUfDryCall_restoreLoop_dfsForestFields'):];res=loop[loop.index(' :\n    (UfDfsAuxiliaryRestored')+3:loop.index(' := by')]
state=b[b.index(' :\n    final.heap')+3:b.index(' := by')]
refs='''    readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)'''
s='''import LNF.Reducible.SourceUfDryCallRestoreReferences

/-! Literal normal execution of the prepared complete restore helper. Both tuple
unpacks select the phase locals. The child receiver is read after the row slice
loop, at the source evaluation point. Actual caller/capture frames derive its
original identity; no desired restored state is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfInsertionRestoreRun (self tuple : Nat)
    (childRows intervalRows : List UfSavedRow) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {outer : List Value} {tree ints rev snap childOld intervalOld childTarget : Nat}
      {snapshot : DfsRestoreInputs}
      {prefixState sliced childState interState rowState reverseState forestAfter final : OwnedHeap}
      (outerUnpack : SourceUfTupleUnpackRun 17 tuple before outer)
      (treeLocal : outer[0]? = some (.reference tree))
      (intsLocal : outer[1]? = some (.reference ints))
      (revLocal : outer[2]? = some (.reference rev))
      (snapLocal : outer[3]? = some (.reference snap))
      (childLocal : outer[4]? = some (.reference childOld))
      (intervalLocal : outer[5]? = some (.reference intervalOld))
      (innerUnpack : SourceUfTupleUnpackRun 6 snap before (snapshotTupleValues snapshot))
      (prefixRun : SourceUfInsertionRestorePrefixRun self tuple before prefixState)
      (childSlices : SourceUfSavedRowsRestoreRun childOld snapshot.children childRows prefixState sliced)
      (childField : readAttribute sliced.heap (.reference tree) "succ" = some (.reference childTarget))
      (childDictionary : SourceShallowDictionaryRestoreRun childTarget childOld sliced childState)
      (interleave : SourceUfDfsInterleaveRun tree snapshot childState interState)
      (intervalRestore : SourceUfOldRowsRestoreRun ints intervalOld snapshot.intervals intervalRows interState rowState)
      (reverseRestore : SourceShallowDictionaryRestoreRun rev snapshot.reverse rowState reverseState)
      (forestRun : SourceUfForestRestoreRun self outer reverseState forestAfter)
      (loopRun : SourceUfLoopRestoreRun self outer forestAfter final) :
      SourceUfInsertionRestoreRun self tuple childRows intervalRows before final

private theorem snapshotTupleValues_injective {left right : DfsRestoreInputs}
    (equal : snapshotTupleValues left = snapshotTupleValues right) : left = right := by
  cases left
  cases right
  simp_all [snapshotTupleValues]

private theorem capture_childReceiver {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    cases dfs with
    | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField

'''
s+=base+selections+'''    {final : OwnedHeap}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows dryAfter final) :
    ('''+refs.strip()+''') ∧
    ('''+state.strip()+''') ∧
    ('''+res.strip()+''') := by
  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs '''+args+''' forestOwned reads items capture registration edge dfs dry
  have originalChild := capture_childReceiver capture
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame '''+caller+'''
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using originalChild
  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState sliced childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have outerValues : outer = ufInsertionTupleValues targets saved := by
      cases outerUnpack with
      | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    simp only [outerValues,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq,Value.reference.injEq] at treeLocal intsLocal revLocal snapLocal childLocal intervalLocal
    subst_vars
    have snapshotEqual : snapshot = saved.dfs := by
      cases innerUnpack with
      | unpack read length =>
        exact snapshotTupleValues_injective (Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.1.dfsTuple)))
    subst_vars
    have prefixChild := (sourceUfPrefix_namedFieldFrame (address := targets.tree)
      (by decide : "succ" ≠ "dfs_tree") (by decide : "succ" ≠ "dfs_int")
      (by decide : "succ" ≠ "dfs_revint") prefixRun).trans dryChild
    obtain ⟨entries,fieldOrder,treeTyped⟩ := ufReadAttribute_beforeType prefixChild
    have slicedFrame : sliced.heap targets.tree = prefixState.heap targets.tree := by
      cases childSlices with
      | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame treeTyped loop
    have slicedChild : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
      simpa only [readAttribute,slicedFrame] using prefixChild
    have childEqual := Value.reference.inj (Option.some.inj (childField.symm.trans slicedChild))
    subst_vars
    have childRestore := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    exact ⟨sourceUfDryCall_restoreLoop_dfsReferences '''+full+''',
      sourceUfDryCall_restoreLoop_state '''+full+''',
      sourceUfDryCall_restoreLoop_dfsForestFields '''+full+''' forestComplete⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfInsertionRestoreRun.lean').write_text(s)
