module

public import LNF.Reducible.SourceLnfCommitRecords

public section

/-! Whole _commit_overlay: actual tuple slots, chronological record loop,
    current demotion list, decrement BEFORE first predecessor test, type
    write BEFORE repeated test, and optional self-count increment. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfCommitPredSelf (heap : Heap) (pred : Nat) (head : Int) : Option Bool := do
  let children ← readSubscript heap (.reference pred) (.integer head)
  nativeIntSetContains heap children head

inductive SourceLnfMaybeCountRun (counts index : Nat) (delta : Int) : Bool → OwnedHeap → OwnedHeap → Prop where
  | skip (state : OwnedHeap) : SourceLnfMaybeCountRun counts index delta false state state
  | adjust {before after : OwnedHeap} (run : SourceLnfCountAdjustRun counts index delta before after) : SourceLnfMaybeCountRun counts index delta true before after

theorem sourceLnfMaybeCountRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {index : Nat} {delta : Int} {guard : Bool}
    (run : SourceLnfMaybeCountRun layout.counts index delta guard before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | skip => exact .done _
  | adjust run => exact sourceLnfCountAdjustRun_history run

inductive SourceLnfCommitDemoteRun (counts types pred : Nat) (head : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | demote {reduced after : OwnedHeap} {typed : Heap} {firstSelf secondSelf : Bool}
      (decrement : SourceLnfCountAdjustRun counts 1 (-1) before reduced)
      (first : sourceLnfCommitPredSelf reduced.heap pred head = some firstSelf)
      (write : dictionaryWrite reduced.heap (.reference types) head (.integer (if firstSelf then 3 else 0)) = some typed)
      (second : sourceLnfCommitPredSelf typed pred head = some secondSelf)
      (increment : SourceLnfMaybeCountRun counts 0 1 secondSelf ⟨typed,reduced.owners⟩ after) : SourceLnfCommitDemoteRun counts types pred head before after

theorem sourceLnfCommitDemoteRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {pred : Nat} {head : Int}
    (run : SourceLnfCommitDemoteRun layout.counts layout.types pred head before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | demote decrement first write second increment =>
    exact sourceLnfMaintainedWriteHistory_trans (sourceLnfCountAdjustRun_history decrement)
      (.step (.kind write) (sourceLnfMaybeCountRun_history increment))

inductive SourceLnfCommitDemoteListRun (counts types pred : Nat) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfCommitDemoteListRun counts types pred [] state state
  | step {head : Int} {rest : List Int} {before middle after : OwnedHeap}
      (demote : SourceLnfCommitDemoteRun counts types pred head before middle)
      (tail : SourceLnfCommitDemoteListRun counts types pred rest middle after) : SourceLnfCommitDemoteListRun counts types pred (head :: rest) before after

theorem sourceLnfCommitDemoteListRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {pred : Nat} {heads : List Int}
    (run : SourceLnfCommitDemoteListRun layout.counts layout.types pred heads before after) : SourceLnfMaintainedWriteHistory layout before after := by
  induction run with
  | done => exact .done _
  | step demote tail ih => exact sourceLnfMaintainedWriteHistory_trans (sourceLnfCommitDemoteRun_history demote) ih

inductive SourceLnfCommitOverlayRun (overlay : SourceLnfOverlayLayout) (layout : SourceLnfStateLayout) (demotes pred : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | commit {records : List Value} {heads : List Int} {recorded after : OwnedHeap}
      (headsRead : readSubscript before.heap (.reference overlay.tuple) (.integer 0) = some (.reference overlay.heads))
      (committedRead : readSubscript before.heap (.reference overlay.tuple) (.integer 1) = some (.reference overlay.committed))
      (recordsRead : sourceLnfArrayValues before.heap overlay.committed = some records)
      (recordLoop : SourceLnfCommitRecordListRun overlay.heads layout.counts layout.headers layout.types records before recorded)
      (demotesRead : deletionArrayInts recorded.heap (.reference demotes) = some heads)
      (demoteLoop : SourceLnfCommitDemoteListRun layout.counts layout.types pred heads recorded after) : SourceLnfCommitOverlayRun overlay layout demotes pred before after

theorem sourceLnfCommitOverlayRun_history {before after : OwnedHeap} {overlay : SourceLnfOverlayLayout} {layout : SourceLnfStateLayout} {demotes pred : Nat}
    (run : SourceLnfCommitOverlayRun overlay layout demotes pred before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | commit headsRead committedRead recordsRead recordLoop demotesRead demoteLoop =>
    exact sourceLnfMaintainedWriteHistory_trans (sourceLnfCommitRecordListRun_history recordLoop) (sourceLnfCommitDemoteListRun_history demoteLoop)

theorem sourceLnfCommitOverlayRun_result {before after : OwnedHeap} {overlay : SourceLnfOverlayLayout} {layout : SourceLnfStateLayout} {demotes tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfCommitOverlayRun overlay layout demotes pred before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after :=
  sourceLnfMaintainedWriteHistory_result storage memory (sourceLnfCommitOverlayRun_history run)

theorem sourceLnfCommitOverlayRun_overlayMemory {origin : Heap} {before after : OwnedHeap} {overlay : SourceLnfOverlayLayout} {layout : SourceLnfStateLayout}
    {demotes tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred) (memory : SourceLnfStateMemory before layout)
    (overlayMemory : SourceLnfOverlayMemory origin before overlay) (run : SourceLnfCommitOverlayRun overlay layout demotes pred before after) :
    SourceLnfOverlayMemory origin after overlay := by
  have result := sourceLnfCommitOverlayRun_result storage memory run
  have heads := result.2.2 _ _ overlayMemory.headsOwned (by simp [SourceLnfOutsideRegion])
  have committed := result.2.2 _ _ overlayMemory.committedOwned (by simp [SourceLnfOutsideRegion])
  have tuple := result.2.2 _ _ overlayMemory.tupleOwned (by simp [SourceLnfOutsideRegion])
  exact ⟨result.1.core.live,overlayMemory.headsFresh,overlayMemory.committedFresh,overlayMemory.tupleFresh,
    heads.2.trans overlayMemory.headsOwned,committed.2.trans overlayMemory.committedOwned,tuple.2.trans overlayMemory.tupleOwned,
    by simpa only [heads.1] using overlayMemory.headsTyped,
    by simpa only [committed.1] using overlayMemory.committedTyped,tuple.1.trans overlayMemory.tupleTyped⟩

end LNF.Reducible.DfsD3
