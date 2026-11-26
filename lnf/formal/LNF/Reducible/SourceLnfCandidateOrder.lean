module

public import LNF.Reducible.SourceLnfCandidateAttempt

public section

/-! Actual set(moved) then union with affected, readonly dfs_int[v][0]
    key calls, and fresh sorted-list result. As in the existing rebuild
    storage model, ANY output permutation is permitted: original-field
    preservation is independent of order. Stable/decreasing/native sort
    correspondence is an explicit residual, not assumed proved here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfUnionValues (left right : List Int) : List Int := (left ++ right).eraseDups

inductive SourceLnfSetUnionRun (left right union : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | union {leftValues rightValues values : List Int} {after : OwnedHeap}
      (leftRead : deletionSetInts before.heap (.reference left) = some leftValues)
      (rightRead : deletionSetInts before.heap (.reference right) = some rightValues)
      (leftUnique : leftValues.Nodup) (rightUnique : rightValues.Nodup)
      (enumeration : values.Perm (sourceLnfUnionValues leftValues rightValues))
      (allocate : allocateOwned before union (.privateStorage 61) (.set (values.map Value.integer)) = some after) :
      SourceLnfSetUnionRun left right union before after

theorem sourceLnfSetUnionRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {left right union : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfSetUnionRun left right union before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | union leftRead rightRead leftUnique rightUnique enumeration allocate =>
    exact ⟨existingObjects_trans oldFrame (allocateOwned_existingObjects allocate), sourceLnfOverlayMemory_allocate memory allocate⟩

inductive SourceLnfCandidateOrderRun (layout : SourceLnfOverlayLayout) (moved affected : Nat)
    (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | sort {copied union ordering : Nat} {copyState unionState after : OwnedHeap} {values ordered keys : List Int}
      (copy : SourceLnfSetCopyRun moved copied before copyState)
      (combine : SourceLnfSetUnionRun copied affected union copyState unionState)
      (enumerate : deletionSetInts unionState.heap (.reference union) = some values)
      (keyReads : sourceRebuildSortKeys unionState.heap layout.intervals (values.map Value.integer) = some keys)
      (permutation : ordered.Perm values)
      (allocate : allocateOwned unionState ordering (.privateStorage 62) (.array (ordered.map Value.integer)) = some after) :
      SourceLnfCandidateOrderRun layout moved affected before ordering after

theorem sourceLnfCandidateOrderRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {moved affected ordering : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidateOrderRun layout moved affected before ordering after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | sort copy combine enumerate keyReads permutation allocate =>
    have first := sourceLnfSetCopyRun_protect memory oldFrame copy
    have second := sourceLnfSetUnionRun_protect first.2.1 first.1 combine
    exact ⟨existingObjects_trans second.1 (allocateOwned_existingObjects allocate), sourceLnfOverlayMemory_allocate second.2 allocate⟩

theorem sourceLnfCandidateOrderRun_array {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected ordering : Nat} (run : SourceLnfCandidateOrderRun layout moved affected before ordering after) :
    (∃ values, after.heap ordering = some (.array values)) ∧ after.owners ordering = some (.privateStorage 62) := by
  cases run with
  | sort copy combine enumerate keyReads permutation allocate =>
    exact ⟨⟨_, (allocateOwned_new_role allocate).2⟩, (allocateOwned_new_role allocate).1⟩

end LNF.Reducible.DfsD3
