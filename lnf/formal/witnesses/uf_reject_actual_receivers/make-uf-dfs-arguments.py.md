from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceUfRejectActualReceivers.lean').read_text();start=s.index('theorem sourceUfReject_dryEscape_actualReceiverCalls');sig=s[start:s.index('    (dfs :',start)]
sig=sig.replace('sourceUfReject_dryEscape_actualReceiverCalls','sourceUfInsertionPreamble_candidateDfsArguments').replace('    (selfOwned : before.owners self = some (.privateStorage token))\n','').replace('    (notFrame : token ≠ 0)\n','').replace('    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))\n','').replace('{before captured registered inserted probed final : OwnedHeap}', '{before captured registered inserted : OwnedHeap}').replace('{self successors predecessors token : Nat}', '{self successors predecessors : Nat}')
sig=sig.rstrip()
# Last parameter edge ends with ), so add conclusion directly.
body=''' :
    readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
    readAttribute inserted.heap (.reference self) "succ" = some (.reference successors) := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  have guards := sourceUfReject_fixedVertex_guardBinding succTyped predTyped xRead yRead predRead succRow predRow preamble
  cases preamble with
  | preamble capture successor predecessor registration =>
    have identity := guards.2.1
    subst registered
    have capturedFrame := sourceUfInsertionCapture_existingFrame capture
    have original :
        readAttribute before.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
        readAttribute before.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
        readAttribute before.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
      cases capture with
      | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
        exact ⟨treeRead,intRead,revRead⟩
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType original.1
    have captureFrame := capturedFrame _ _ typed
    have edgeFrame := sourceCallerEdgeRun_nonSetFrame edge _ _ (captureFrame.trans typed) trivial
    have fields : ∀ name, readAttribute inserted.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
      intro name
      simp only [readAttribute,edgeFrame,captureFrame]
    exact ⟨(fields "dfs_tree").trans original.1,
      (fields "dfs_int").trans original.2.1,
      (fields "dfs_revint").trans original.2.2,(fields "succ").trans succField⟩
'''
(p/'SourceUfCandidateDfsArguments.lean').write_text('import LNF.Reducible.SourceUfRejectActualReceivers\n\n/-! Actual candidate DFS argument reads derived from capture and native edit. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+sig+body+'\nend LNF.Reducible.DfsD3\n')
