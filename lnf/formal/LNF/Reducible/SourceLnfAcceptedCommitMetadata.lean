module

public import LNF.Reducible.SourceLnfCommitOverlay

public section

/-! SAME private make/accepted rehang/commit, including deletion's actual
    curloops allocation. This is its commit PREFIX: later deletion dispatch
    is retained as an open enclosing-caller obligation. Actual LNF cleanup
    and registration read BOTH tuple operands before either dictionary effect. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfOriginalEffects_currentMetadata {before after : OwnedHeap} {layout : SourceLnfStateLayout} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (objects : ExistingObjectFrame before.heap after.heap) (effects : SourceLnfEffectHistory before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  have owners := sourceLnfEffectHistory_oldOwners storage.core.live effects
  have allFrame : StoredRegionFrame before after (fun _ => True) := by
    intro address role owned member
    obtain ⟨object,typed⟩ := storage.core.live address role owned
    exact ⟨objects _ _ typed,(owners _ _ owned).trans owned.symm⟩
  obtain ⟨clock⟩ := storage.core.clock
  have newStorage : CallerGraphStorage after tree children intervals reverse succ pred :=
    ⟨⟨sourceLnfEffectHistory_live storage.core.live effects,
      sourceLnfTreeFields_afterFrame storage.core.fields objects owners,
      sourceLnfChildren_afterFrame storage.core.children objects owners,⟨sourceLnfClock_afterFrame clock objects owners⟩⟩,
      graphPayloadFrame_registry storage.successors (fun address role owned member => allFrame address role owned trivial),
      graphPayloadFrame_registry storage.predecessors (fun address role owned member => allFrame address role owned trivial)⟩
  have lnfFrame := sourceLnfStateMemory_payloadFrame memory (fun address role owned member => allFrame address role owned trivial)
  exact ⟨newStorage,sourceLnfStateMemory_afterFrame memory lnfFrame,fun address role owned member => allFrame address role owned trivial⟩

inductive SourceLnfDeletionRepairCommitPrefixRun (layout : SourceLnfStateLayout) (capture : SourceLnfClosureCapture) (movedValue : Value)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | commit {curloops moved demotes : Nat} {started made repaired after : OwnedHeap}
      (allocate : allocateOwned before curloops (.privateStorage 70) (.dictionary (fun _ => none) []) = some started)
      (movedRead : movedValue = .reference moved)
      (make : SourceMakeLnfOverlayRun (sourceLnfStateCapture layout capture).overlay started made)
      (repair : SourceLnfRehangRepairRun (sourceLnfStateCapture layout capture) layout.types moved made repaired (.reference demotes))
      (write : SourceLnfCommitOverlayRun (sourceLnfStateCapture layout capture).overlay layout demotes capture.pred repaired after) :
      SourceLnfDeletionRepairCommitPrefixRun layout capture movedValue before after

theorem sourceLnfDeletionRepairCommitPrefixRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {moved : Value} {children reverse succ : Nat}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfDeletionRepairCommitPrefixRun layout capture moved before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  cases run with
  | commit allocate movedRead make repair write =>
    have frames := sourceMakeOverlay_rehang_originalFields (allocateOwned_live storage.core.live allocate) make repair
    have oldObjects := existingObjects_trans (allocateOwned_existingObjects allocate) frames.1
    have effects : SourceLnfEffectHistory before _ := .allocate allocate
      (sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make) (sourceLnfRehang_effectHistory repair))
    have current := sourceLnfOriginalEffects_currentMetadata storage memory oldObjects effects
    have result := sourceLnfCommitOverlayRun_result current.1 current.2.1 write
    exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_trans current.2.2 result.2.2⟩

inductive SourceLnfRemoveNodeCallRun (tuple : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | remove {headers types : Value} {headed after : Heap}
      (headersRead : readSubscript before.heap (.reference tuple) (.integer 1) = some headers)
      (typesRead : readSubscript before.heap (.reference tuple) (.integer 2) = some types)
      (headerDelete : dictionaryDelete before.heap headers node = some headed)
      (typeDelete : dictionaryDelete headed types node = some after) : SourceLnfRemoveNodeCallRun tuple node before ⟨after,before.owners⟩

theorem sourceLnfRemoveNodeCallRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfRemoveNodeCallRun layout.tuple node before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | @remove headers types headed after headersRead typesRead headerDelete typeDelete =>
    have headerOperand : headers = .reference layout.headers := Option.some.inj (headersRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have typeOperand : types = .reference layout.types := Option.some.inj (typesRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst headers
    subst types
    exact .step (.deleteHeader headerDelete) (.step (.deleteKind typeDelete) (.done _))

theorem sourceLnfAddNodeRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (memory : SourceLnfStateMemory before layout) (run : SourceLnfAddNodeRun layout.tuple node before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | @add headers types headed after headersRead typesRead headerWrite typeWrite =>
    have headerOperand : headers = .reference layout.headers := Option.some.inj (headersRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have typeOperand : types = .reference layout.types := Option.some.inj (typesRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst headers
    subst types
    exact .step (.header headerWrite) (.step (.kind typeWrite) (.done _))

end LNF.Reducible.DfsD3
