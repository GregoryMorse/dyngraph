module

public import LNF.Reducible.SourceLnfDeletionTail

public section

/-! Whole logical finite do_dec callback: actual moved prefix, every normal
    dispatcher branch and irreducible rejection before commit. Source local
    allocations derive ownership; no AFTER frame/memory/oracle certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfDeletionDispatchRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache : Nat) (source target : Int) (forward : Bool) (before : OwnedHeap) : OwnedHeap → Prop where
  | self {after : OwnedHeap} (same : source = target)
      (run : SourceLnfDeletionSelfRun layout source before after) :
      SourceLnfDeletionDispatchRun capture layout cache source target forward before after
  | trivial (different : source ≠ target)
      (guard : sourceLnfDeletionTrivialGuard before.heap layout.headers capture.overlay.intervals forward source target = some true) :
      SourceLnfDeletionDispatchRun capture layout cache source target forward before before
  | outer (different : source ≠ target)
      (trivialGuard : sourceLnfDeletionTrivialGuard before.heap layout.headers capture.overlay.intervals forward source target = some false)
      (guard : sourceLnfDeletionOuterGuard before.heap layout.headers layout.types source = some true) :
      SourceLnfDeletionDispatchRun capture layout cache source target forward before before
  | selectedNone {after : OwnedHeap} (different : source ≠ target)
      (trivialGuard : sourceLnfDeletionTrivialGuard before.heap layout.headers capture.overlay.intervals forward source target = some false)
      (outerGuard : sourceLnfDeletionOuterGuard before.heap layout.headers layout.types source = some false)
      (select : SourceLnfDeletionSelectionRun capture layout cache source target before none after) :
      SourceLnfDeletionDispatchRun capture layout cache source target forward before after
  | selectedSome {head : Int} {work : Nat} {selected after : OwnedHeap} (different : source ≠ target)
      (trivialGuard : sourceLnfDeletionTrivialGuard before.heap layout.headers capture.overlay.intervals forward source target = some false)
      (outerGuard : sourceLnfDeletionOuterGuard before.heap layout.headers layout.types source = some false)
      (select : SourceLnfDeletionSelectionRun capture layout cache source target before (some (head,work)) selected)
      (tail : SourceLnfDeletionTailRun capture layout cache work head source target selected after) :
      SourceLnfDeletionDispatchRun capture layout cache source target forward before after

theorem sourceLnfDeletionDispatchRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache children reverse succ : Nat} {source target : Int} {forward : Bool}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70))
    (run : SourceLnfDeletionDispatchRun capture layout cache source target forward before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | self same run =>
    have result := sourceLnfMaintainedWriteHistory_result storage memory (sourceLnfDeletionSelfRun_history run)
    exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_deletion result.2.2⟩
  | trivial => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | outer => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | selectedNone different trivialGuard outerGuard select =>
    have result := sourceLnfDeletionSelectionRun_result storage memory cacheOwned select
    exact ⟨result.1,result.2.1,result.2.2.1⟩
  | selectedSome different trivialGuard outerGuard select tail =>
    have first := sourceLnfDeletionSelectionRun_result storage memory cacheOwned select
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionSelectionRun_effects select)
    have second := sourceLnfDeletionTailRun_result first.1 first.2.1 (owners _ _ cacheOwned) (first.2.2.2 _ _ rfl) tail
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2.1 second.2.2⟩

inductive SourceLnfDeletionOutcome where
  | returnedNone
  | irreducibleError

inductive SourceLnfDeletionCallbackRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (source target : Int) (forward : Bool) (moved : Value) (before : OwnedHeap) : OwnedHeap → SourceLnfDeletionOutcome → Prop where
  | returned {cache : Nat} {entered after : OwnedHeap}
      (entry : SourceLnfDeletionEntryRun layout capture moved cache before entered)
      (dispatch : SourceLnfDeletionDispatchRun (sourceLnfStateCapture layout capture) layout cache source target forward entered after) :
      SourceLnfDeletionCallbackRun capture layout source target forward moved before after .returnedNone
  | rejected {after : OwnedHeap}
      (run : SourceLnfDeletionRejectRun (sourceLnfStateCapture layout capture)
        ⟨source,target,forward,layout.counts,layout.types,moved⟩ before after) :
      SourceLnfDeletionCallbackRun capture layout source target forward moved before after .irreducibleError

theorem sourceLnfDeletionCallbackRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {children reverse succ : Nat} {source target : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfDeletionCallbackRun capture layout source target forward moved before after outcome) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | returned entry dispatch =>
    have first := sourceLnfDeletionEntryRun_result storage memory entry
    have second := sourceLnfDeletionDispatchRun_result (capture := sourceLnfStateCapture layout capture) first.1 first.2.1 first.2.2.2 dispatch
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2.1 second.2.2⟩
  | rejected run =>
    have result := sourceLnfOriginalEffects_currentMetadata storage memory
      (sourceLnfDeletionRejectRun_originalFields storage.core.live run) (sourceLnfDeletionReject_effectHistory run)
    exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_deletion result.2.2⟩

end LNF.Reducible.DfsD3
