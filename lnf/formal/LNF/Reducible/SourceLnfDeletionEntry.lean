module

public import LNF.Reducible.SourceLnfDeletionCachedFind

public section

/-! Actual curloops allocation and moved gate before ANY dispatcher read.
    Accepted repair/commit is the existing SAME prefix; cache ownership after
    it is derived from allocation and actual effects, not a future certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfDeletionEntryRun (layout : SourceLnfStateLayout) (capture : SourceLnfClosureCapture)
    (moved : Value) (cache : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | none {after : OwnedHeap}
      (movedRead : moved = .none)
      (allocate : allocateOwned before cache (.privateStorage 70) (.dictionary (fun _ => none) []) = some after) :
      SourceLnfDeletionEntryRun layout capture moved cache before after
  | commit {movedCell demotes : Nat} {started made repaired after : OwnedHeap}
      (allocate : allocateOwned before cache (.privateStorage 70) (.dictionary (fun _ => none) []) = some started)
      (movedRead : moved = .reference movedCell)
      (make : SourceMakeLnfOverlayRun (sourceLnfStateCapture layout capture).overlay started made)
      (repair : SourceLnfRehangRepairRun (sourceLnfStateCapture layout capture) layout.types movedCell made repaired (.reference demotes))
      (write : SourceLnfCommitOverlayRun (sourceLnfStateCapture layout capture).overlay layout demotes capture.pred repaired after) :
      SourceLnfDeletionEntryRun layout capture moved cache before after

theorem sourceLnfDeletionEntryRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {moved : Value} {cache children reverse succ : Nat}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfDeletionEntryRun layout capture moved cache before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧
      SourceLnfDeletionFrame before after ∧ after.owners cache = some (.privateStorage 70) := by
  cases run with
  | none movedRead allocate =>
    have result := sourceLnfDeletion_allocate storage memory allocate
    exact ⟨result.1,result.2.1,result.2.2,(allocateOwned_new_role allocate).1⟩
  | commit allocate movedRead make repair write =>
    have whole : SourceLnfDeletionRepairCommitPrefixRun layout capture moved before after := .commit allocate movedRead make repair write
    have result := sourceLnfDeletionRepairCommitPrefixRun_result storage memory whole
    have startedLive := allocateOwned_live storage.core.live allocate
    have frames := sourceMakeOverlay_rehang_originalFields startedLive make repair
    have oldObjects := existingObjects_trans (allocateOwned_existingObjects allocate) frames.1
    have effects : SourceLnfEffectHistory before _ := .allocate allocate
      (sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make) (sourceLnfRehang_effectHistory repair))
    have current := sourceLnfOriginalEffects_currentMetadata storage memory oldObjects effects
    have cacheOwned := sourceLnfEffectHistory_oldOwners startedLive
      (sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make) (sourceLnfRehang_effectHistory repair)) _ _ (allocateOwned_new_role allocate).1
    have committed := sourceLnfCommitOverlayRun_result current.1 current.2.1 write
    have finalOwner := (committed.2.2 cache (.privateStorage 70) cacheOwned (by simp [SourceLnfOutsideRegion])).2.trans cacheOwned
    exact ⟨result.1,result.2.1,sourceLnfOutsideFrame_deletion result.2.2,finalOwner⟩

inductive SourceLnfDeletionSelfRun (layout : SourceLnfStateLayout) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | unchanged {kind : Value}
      (read : readSubscript before.heap (.reference layout.types) (.integer node) = some kind)
      (notSelf : kind ≠ .integer 3) : SourceLnfDeletionSelfRun layout node before before
  | demote {typed : Heap} {after : OwnedHeap}
      (read : readSubscript before.heap (.reference layout.types) (.integer node) = some (.integer 3))
      (write : dictionaryWrite before.heap (.reference layout.types) node (.integer 0) = some typed)
      (count : SourceLnfCountAdjustRun layout.counts 0 (-1) ⟨typed,before.owners⟩ after) :
      SourceLnfDeletionSelfRun layout node before after

theorem sourceLnfDeletionSelfRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (run : SourceLnfDeletionSelfRun layout node before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | unchanged => exact .done _
  | demote read write count => exact .step (.kind write) (sourceLnfCountAdjustRun_history count)

@[expose] def sourceLnfDeletionTrivialGuard (heap : Heap) (headers intervals : Nat) (forward : Bool) (source target : Int) : Option Bool := do
  if forward then return true
  let cross ← sourceCallerBackCross heap intervals source target
  if !cross then return false
  let header ← sourceLnfIntSubscript heap headers target
  return header = 0

@[expose] def sourceLnfDeletionOuterGuard (heap : Heap) (headers types : Nat) (source : Int) : Option Bool := do
  let header ← sourceLnfIntSubscript heap headers source
  if header ≠ 0 then return false
  let first ← sourceLnfIntSubscript heap types source
  if first = 0 then return true
  let second ← sourceLnfIntSubscript heap types source
  return second = 3

end LNF.Reducible.DfsD3
