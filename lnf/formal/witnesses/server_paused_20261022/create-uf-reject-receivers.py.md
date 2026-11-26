from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
# Reuse actual fixed-vertex preamble proof, removing the ESCAPE suffix.
s=(f/'SourceUfRejectGraphReceivers.lean').read_text();a=s.index('theorem sourceUfReject_dryEscape_graphReceiverBinding');b=s.index('    {error : Bool}',a)
p=s[a:b].replace('sourceUfReject_dryEscape_graphReceiverBinding','sourceUfInsertionPreamble_graphFieldReads')
p=p.replace(' inserted probed final :',' inserted probed :')
p+='''    : readAttribute registered.heap (.reference self) name = some (.reference target) ∧
    readAttribute inserted.heap (.reference self) name = some (.reference target) ∧
    readAttribute probed.heap (.reference self) name = some (.reference target) ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    probed.owners self = some (.privateStorage token) := by
'''
a=s.index('  obtain ⟨succEntries',b);b=s.index('    cases rejection with',a);p+=s[a:b]
p+='''    exact ⟨by simpa only [readAttribute,captureFrame] using original,
      by simpa only [readAttribute,edgeFrame,captureFrame] using original,probedField,
      (sourceCallerInsertionDfsRun_result (sourceCallerEdgeRun_storage capturedStorage edge) dfs).1,
      sourceCallerInsertionDfsRun_oldOwners (sourceCallerEdgeRun_storage capturedStorage edge) dfs _ _ insertedOwned⟩
'''
(f/'SourceUfInsertionGraphFields.lean').write_text('import LNF.Reducible.SourceUfRejectGraphReceivers\n\n/-! Native caller graph fields through actual fixed-vertex capture, edge and DFS. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+p+'\nend LNF.Reducible.DfsD3\n')
# Native fallback assign frames already used by original counter proof.
s=(f/'SourceUfFallbackRejectCounter.lean').read_text();a=s.index('private theorem assign_set');b=s.index('theorem sourceUfFallbackReject_counterAndCompletion',a);private=s[a:b]
body='''
def UfInsertionRejectReceiverCalls (self successors predecessors tuple : Nat)
    (x y : Int) (hadSucc hadPred error : Bool) (final : OwnedHeap) (completion : UfRejectCompletion) : Prop :=
  ∃ (entry cleaned restored middle : OwnedHeap) (childRows intervalRows : List UfSavedRow),
    SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred entry cleaned ∧
    readAttribute entry.heap (.reference self) "succ" = some (.reference successors) ∧
    SourceUfRejectDiscardRun successors x y hadSucc entry middle ∧
    readAttribute middle.heap (.reference self) "pred" = some (.reference predecessors) ∧
    SourceUfRejectDiscardRun predecessors y x hadPred middle cleaned ∧
    SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored ∧
    SourceUfRejectReturnRun self error restored final completion ∧
    readAttribute final.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute final.heap (.reference self) "pred" = some (.reference predecessors)

private theorem tail_receivers {entry cleaned restored final : OwnedHeap}
    {self successors predecessors tuple : Nat} {x y : Int} {hadSucc hadPred error : Bool}
    {completion : UfRejectCompletion} {childRows intervalRows : List UfSavedRow}
    (succField : readAttribute entry.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute entry.heap (.reference self) "pred" = some (.reference predecessors))
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred entry cleaned)
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    UfInsertionRejectReceiverCalls self successors predecessors tuple x y hadSucc hadPred error final completion := by
  obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType succField
  have frame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ typed trivial
  have cleanSucc : readAttribute cleaned.heap (.reference self) "succ" = some (.reference successors) := by
    simpa only [readAttribute,frame] using succField
  have cleanPred : readAttribute cleaned.heap (.reference self) "pred" = some (.reference predecessors) := by
    simpa only [readAttribute,frame] using predField
  have restoredSucc := sourceUfInsertionRestore_graphPointerFrame (Or.inl rfl) cleanSucc restore
  have restoredPred := sourceUfInsertionRestore_graphPointerFrame (Or.inr rfl) cleanPred restore
  have finalSucc := ((sourceUfRejectReturn_frames finish).2.2.1 self "succ" (by decide)).trans restoredSucc
  have finalPred := ((sourceUfRejectReturn_frames finish).2.2.1 self "pred" (by decide)).trans restoredPred
  obtain ⟨middle,succRead,first,predRead,second⟩ := sourceUfRejectCleanup_graphReceiverEvaluations succField predField cleanup
  exact ⟨entry,cleaned,restored,middle,childRows,intervalRows,cleanup,succRead,first,predRead,second,restore,finish,finalSucc,finalPred⟩

private theorem fallback_fields {before entered failed : OwnedHeap} {layout : TreeConstructorLayout}
    {self successors predecessors sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {count : Int}
    (live : StorageLive before) (registry : GraphCellRegistry before successors)
    (owned : before.owners self = some (.privateStorage token))
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count+1)) = some entered)
    (failure : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed) :
    readAttribute failed.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute failed.heap (.reference self) "pred" = some (.reference predecessors) := by
  have enteredOwned : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners increment] using owned
  have newLive := ownedTreeAttributeAssign_live live increment
  have newRegistry := assign_graph registry increment
  exact ⟨(sourceUfFallbackFailure_callerNamedFieldFrame newLive newRegistry enteredOwned
    (by decide) (by decide) (by decide) failure).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "succ" ≠ "fallback_ops") increment).trans succField),
    (sourceUfFallbackFailure_callerNamedFieldFrame newLive newRegistry enteredOwned
      (by decide) (by decide) (by decide) failure).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "pred" ≠ "fallback_ops") increment).trans predField)⟩

theorem sourceUfInsertionReject_branchReceiverCalls {probed final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {x y : Int} {hadSucc hadPred error : Bool} {completion : UfRejectCompletion}
    (storage : CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : probed.owners self = some (.privateStorage token))
    (succField : readAttribute probed.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute probed.heap (.reference self) "pred" = some (.reference predecessors))
    (branch : SourceUfInsertionRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    UfInsertionRejectReceiverCalls self successors predecessors saved.tuple x y hadSucc hadPred error final completion := by
  cases branch with
  | tree run =>
    cases run with
    | caught nonSelf tree parent counter increment costRead failure cleanup restore finish =>
      have fields := fallback_fields storage.core.live storage.successors owned succField predField increment failure
      exact tail_receivers fields.1 fields.2 cleanup restore finish
  | header run =>
    cases run with
    | header different tree parentRead nonTree intervalRead back headerRead nonzero established ancestor cleanup restore finish =>
      exact tail_receivers succField predField cleanup restore finish
  | escape run =>
    cases run with
    | escape dry cleanup restore finish =>
      exact tail_receivers
        (sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succField dry)
        (sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predField dry) cleanup restore finish
  | foreign run =>
    cases run with
    | caught dry counter increment costRead failure cleanup restore finish =>
      have dryStorage := sourceUfDryCall_storage storage.core.live storage.core.fields dry
      have dryRegistry := (sourceUfDryCall_graphRegistry storage.successors dry).1
      have fields := fallback_fields dryStorage.1 dryRegistry (dryStorage.2.2 _ _ owned)
        (sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succField dry)
        (sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predField dry) increment failure
      exact tail_receivers fields.1 fields.2 cleanup restore finish
'''
(f/'SourceUfInsertionRejectReceivers.lean').write_text('import LNF.Reducible.SourceUfInsertionReject\nimport LNF.Reducible.SourceUfInsertionGraphFields\nimport LNF.Reducible.SourceUfCandidateDfsArguments\n\n/-! Both graph receivers at actual explicit rejection cleanup and FINAL heap. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+private+body+'\nend LNF.Reducible.DfsD3\n')
# Common caller from native BEFORE field reads.
s=(f/'SourceUfInsertionReject.lean').read_text();a=s.index('theorem sourceUfInsertionReject_dispatchCases');b=s.index('    (parentOwned',a)
# use shorter domain: only maintained storage, caller role and graph fields.
base=s[a:b].replace('sourceUfInsertionReject_dispatchCases','sourceUfInsertionReject_graphReceiverReads')
a=s.index('    {succCell predCell',b);b=s.index('    (lpOwned',a);base+=s[a:b]
base=base.replace('    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}\n','').replace(' {data : UfInsertionPayload}','')
a=base.index('    {succCell predCell')
base=base[:a]+'''    (selfOwned : before.owners self = some (.privateStorage token)) (notFrame : token ≠ 0)
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
'''+base[a:]
base+='''    {error : Bool} {completion : UfRejectCompletion}
    (branch : SourceUfInsertionRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    (readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
      readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
      readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
      readAttribute inserted.heap (.reference self) "succ" = some (.reference successors)) ∧
    (∃ middle successor predecessor,
      readAttribute registered.heap (.reference self) "succ" = some (.reference successors) ∧
      readSubscript registered.heap (.reference successors) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add registered.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference predecessors) ∧
      readSubscript middle (.reference predecessors) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x inserted.heap) ∧
    UfInsertionRejectReceiverCalls self successors predecessors saved.tuple x y hadSucc hadPred error final completion := by
  have succBinding := sourceUfInsertionPreamble_graphFieldReads (Or.inl rfl) storage predRegistry selfOwned notFrame
    succField xRead yRead predRead succRow predRow preamble edge dfs
  have predBinding := sourceUfInsertionPreamble_graphFieldReads (Or.inr rfl) storage predRegistry selfOwned notFrame
    predField xRead yRead predRead succRow predRow preamble edge dfs
  exact ⟨sourceUfInsertionPreamble_candidateDfsArguments storage predRegistry succField
      xRead yRead predRead succRow predRow preamble edge,
    sourceCallerEdge_graphReceiverEvaluations succBinding.1 predBinding.1 edge,
    sourceUfInsertionReject_branchReceiverCalls succBinding.2.2.2.1 succBinding.2.2.2.2
      succBinding.2.2.1 predBinding.2.2.1 branch⟩
'''
(f/'SourceUfInsertionRejectGraphCalls.lean').write_text('import LNF.Reducible.SourceUfInsertionRejectReceivers\n\n/-! Actual edge/DFS arguments and shared reject receiver calls on the same execution. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+base+'\nend LNF.Reducible.DfsD3\n')
