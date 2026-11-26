from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfFallbackChildReceiver.lean');s=p.read_text()
a=s.index('theorem sourceUfFallbackReject_restoreChild_receiver');b=s.index('\n    (prefixRun :',a)
header=s[a:b].replace('sourceUfFallbackReject_restoreChild_receiver','sourceUfFallbackReject_restoreHelper_childBlock').replace('cleaned after : OwnedHeap','cleaned : OwnedHeap')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
chron='forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'
new=header+'''
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      childState.heap targets.children = before.heap targets.children ∧
      (∀ key address, data.childRefs key = some (.reference address) →
        childState.heap address = before.heap address) := by
  have inputs := sourceUfCaller_registrationDfsFallbackReject_savedInputs ARGS CHRON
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
    have childEqual := sourceUfFallbackReject_restoreChild_receiver ARGS lpOwned CHRON prefixRun childSlices childField
    subst_vars
    have block := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    have restored := sourceUfFallbackReject_restoreChild_originalRows ARGS CHRON prefixRun block
    exact ⟨_,_,prefixRun,block,restored⟩
'''.replace('ARGS',args).replace('CHRON',chron)
s=s.replace('private theorem capture_childReceiver','private theorem snapshotTupleValues_injective {left right : DfsRestoreInputs}\n    (equal : snapshotTupleValues left = snapshotTupleValues right) : left = right := by\n  cases left\n  cases right\n  simp_all [snapshotTupleValues]\n\n'+'private theorem capture_childReceiver')
s=s.replace('\nend LNF.Reducible.DfsD3','\n'+new+'\nend LNF.Reducible.DfsD3')
p.write_text(s)
