module

public import LNF.Reducible.SourceDfsMaintainedRestoreRun

public section

/-! Actual finite primitive updates and WHOLE literal restores may alternate
    arbitrarily often on the SAME heap. Graph/domain decoding is delayed until
    the next backend call. This provenance is not snapshot/caller correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceBackendTransactionHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceBackendTransactionHistory tree children intervals reverse graph state state
  | mutate {before middle after : OwnedHeap}
      (head : MaintainedBackendHistory tree children intervals reverse graph before middle)
      (tail : SourceBackendTransactionHistory tree children intervals reverse graph middle after) :
      SourceBackendTransactionHistory tree children intervals reverse graph before after
  | restore {before middle after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (head : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before middle)
      (tail : SourceBackendTransactionHistory tree children intervals reverse graph middle after) :
      SourceBackendTransactionHistory tree children intervals reverse graph before after

theorem sourceBackendTransactions_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceBackendTransactionHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  induction run with
  | done => exact storage
  | mutate head tail ih => exact ih (maintainedHistory_projection storage head)
  | restore head tail ih => exact ih (sourceDfsRestore_maintained storage head)

theorem sourceBackendTransactions_attributeFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceBackendTransactionHistory tree children intervals reverse graph before after) :
    after.heap tree = before.heap tree := by
  induction run with
  | done => rfl
  | mutate head tail ih =>
    have frame := maintainedHistory_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | restore head tail ih =>
    have frame := sourceDfsRestore_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame

theorem sourceBackendTransactions_dictionaryType {before after : OwnedHeap} {tree children intervals reverse graph dictionary : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceBackendTransactionHistory tree children intervals reverse graph before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | mutate head tail ih => exact ih (maintainedHistory_dictionaryType typed head)
  | restore head tail ih => exact ih (sourceDfsRestore_dictionaryType typed head)

theorem sourceOptionalLevelRestore_absent {before after : OwnedHeap} {tree : Nat} {source : Value}
    (absent : readAttribute before.heap (.reference tree) "level" = none)
    (run : SourceOptionalLevelRestoreRun tree source before after) : source = .none ∧ after = before := by
  cases run with
  | skipped => exact ⟨rfl, rfl⟩
  | enabled field restore => rw [absent] at field; cases field

theorem sourceDfsRestore_absentLevel {before after : OwnedHeap} {tree children intervals reverse childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (absent : readAttribute before.heap (.reference tree) "level" = none)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    snapshot.level = .none := by
  cases run with
  | @restore childRestored parentRestored leveled intervalRestored finalState sliced parent rootChildren childField child parentField pred rootField roots level clock rev =>
    have first := sourceCopiedRestore_attributeFrame typed child
    have second := sourceShallowRestore_attributeFrame (first.trans typed) pred
    have third := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (second.trans (first.trans typed))
    have current : readAttribute sliced (.reference tree) "level" = none := by
      simpa only [readAttribute, third, second, first] using absent
    exact (sourceOptionalLevelRestore_absent current level).1

end LNF.Reducible.DfsD3
