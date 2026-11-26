from pathlib import Path
p=Path('lnf/formal/LNF/Reducible');s=(p/'SourceUfRejectGraphReceivers.lean').read_text()
start=s.index('theorem sourceUfReject_dryEscape_graphReceiverBinding')
sig=s[start:s.index(' :\n    readAttribute registered.heap',start)]
sig=sig.replace('sourceUfReject_dryEscape_graphReceiverBinding','sourceUfReject_dryEscape_actualReceiverCalls').replace(' {target : Nat} {name : String}','').replace('    (selected : name = "succ" ∨ name = "pred")\n','').replace('    (original : readAttribute before.heap (.reference self) name = some (.reference target))','''    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))''')
conclusion=''' :
    (∃ middle successor predecessor,
      readAttribute registered.heap (.reference self) "succ" = some (.reference successors) ∧
      readSubscript registered.heap (.reference successors) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add registered.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference predecessors) ∧
      readSubscript middle (.reference predecessors) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x inserted.heap) ∧
    ∃ (dryAfter cleaned restored cleanupMiddle : OwnedHeap) (body : Nat)
      (childRows intervalRows : List UfSavedRow),
      SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .escape body ∧
      readAttribute dryAfter.heap (.reference self) "succ" = some (.reference successors) ∧
      SourceUfRejectDiscardRun successors x y hadSucc dryAfter cleanupMiddle ∧
      readAttribute cleanupMiddle.heap (.reference self) "pred" = some (.reference predecessors) ∧
      SourceUfRejectDiscardRun predecessors y x hadPred cleanupMiddle cleaned ∧
      SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored ∧
      SourceUfRejectReturnRun self error restored final completion ∧
      readAttribute final.heap (.reference self) "succ" = some (.reference successors) ∧
      readAttribute final.heap (.reference self) "pred" = some (.reference predecessors) := by
  have succBinding := sourceUfReject_dryEscape_graphReceiverBinding (Or.inl rfl)
    storage predRegistry selfOwned notFrame succField xRead yRead predRead succRow predRow preamble edge dfs rejection
  have predBinding := sourceUfReject_dryEscape_graphReceiverBinding (Or.inr rfl)
    storage predRegistry selfOwned notFrame predField xRead yRead predRead succRow predRow preamble edge dfs rejection
  refine ⟨sourceCallerEdge_graphReceiverEvaluations succBinding.1 predBinding.1 edge,?_⟩
  cases rejection with
  | @escape dryAfter cleaned restored after body childRows intervalRows completion dry cleanup restore finish =>
    have drySucc := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succBinding.2.2.1 dry
    have dryPred := sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predBinding.2.2.1 dry
    obtain ⟨middle,succRead,successor,predRead,predecessor⟩ :=
      sourceUfRejectCleanup_graphReceiverEvaluations drySucc dryPred cleanup
    exact ⟨dryAfter,cleaned,restored,middle,body,childRows,intervalRows,dry,
      succRead,successor,predRead,predecessor,restore,finish,
      succBinding.2.2.2.1,predBinding.2.2.2.1⟩
'''
(p/'SourceUfRejectActualReceivers.lean').write_text('import LNF.Reducible.SourceUfRejectGraphReceivers\n\n/-! Both graph receivers bound on the same actual ESCAPE execution. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+sig+conclusion+'\nend LNF.Reducible.DfsD3\n')
