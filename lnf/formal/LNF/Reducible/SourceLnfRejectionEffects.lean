module

public import LNF.Reducible.SourceLnfCandidateEffects

public section

/-! Parent/root/demotion/whole callback operations embed into the same
    chronological effect trace. All old owner annotations and live storage
    then derive from those operations, independently of selected return paths. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfParentAdd_effectHistory {before after : OwnedHeap} {target : Nat} {value : Value}
    (run : SourceLnfParentAddRun target value before after) : SourceLnfEffectHistory before after := by
  cases run with
  | present => exact .done _
  | fresh typed unique scalars scalar absent enumeration => exact .set (.change typed) (.done _)

theorem sourceLnfParentCollect_effectHistory {before after : OwnedHeap} {tree parents : Nat} {nodes : List Int}
    (run : SourceLnfParentCollectRun tree parents nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | add guard read add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfParentAdd_effectHistory add) ih

theorem sourceLnfSetDifference_effectHistory {before after : OwnedHeap} {left right target : Nat}
    (run : SourceLnfSetDifferenceRun left right target before after) : SourceLnfEffectHistory before after := by
  cases run with
  | difference leftRead rightRead leftUnique rightUnique leftScalars rightScalars enumeration allocate => exact .allocate allocate (.done _)

theorem sourceLnfParents_effectHistory {before after : OwnedHeap} {tree moved parents : Nat}
    (run : SourceLnfParentsRun tree moved before parents after) : SourceLnfEffectHistory before after := by
  cases run with
  | parents enumerate allocate collect copy subtractMoved nilAllocate subtractNone =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfParentCollect_effectHistory collect)
      (sourceLnfEffectHistory_trans (sourceLnfSetCopy_effectHistory copy)
        (sourceLnfEffectHistory_trans (sourceLnfSetDifference_effectHistory subtractMoved)
          (.allocate nilAllocate (sourceLnfSetDifference_effectHistory subtractNone)))))

theorem sourceLnfRootWalk_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {seen : Nat} {header : Value} {accepted : Bool}
    (run : SourceLnfRootWalkRun capture seen header before after accepted) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | reject guard mark attempt => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory mark) (sourceLnfCandidateAttempt_effectHistory attempt)
  | advance guard mark attempt parent tail ih =>
    exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory mark)
      (sourceLnfEffectHistory_trans (sourceLnfCandidateAttempt_effectHistory attempt) ih)

theorem sourceLnfRootList_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {seen : Nat} {heads : List Int} {accepted : Bool}
    (run : SourceLnfRootListRun capture seen heads before after accepted) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | reject walk => exact sourceLnfRootWalk_effectHistory walk
  | advance walk tail ih => exact sourceLnfEffectHistory_trans (sourceLnfRootWalk_effectHistory walk) ih

theorem sourceLnfRootPhase_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {moved : Nat} {accepted : Bool} (run : SourceLnfRootPhaseRun capture moved before after accepted) : SourceLnfEffectHistory before after := by
  cases run with
  | phase collect allocate enumerate loop =>
    exact sourceLnfEffectHistory_trans (sourceLnfParents_effectHistory collect) (.allocate allocate (sourceLnfRootList_effectHistory loop))

theorem sourceLnfNewHeadsCollect_effectHistory {before after : OwnedHeap} {target : Nat} {records : List Value}
    (run : SourceLnfNewHeadsCollectRun target records before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip unpack tail ih => exact ih
  | add unpack add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory add) ih

theorem sourceLnfNewHeads_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {target : Nat}
    (run : SourceLnfNewHeadsRun layout before target after) : SourceLnfEffectHistory before after := by
  cases run with
  | collect read allocate loop => exact .allocate allocate (sourceLnfNewHeadsCollect_effectHistory loop)

theorem sourceLnfDemoteList_effectHistory {before after : OwnedHeap} {types newHeads target : Nat} {nodes : List Int}
    (run : SourceLnfDemoteListRun types newHeads target nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | add guard append tail ih => exact .array (arrayAppend_mutation _ _ _ _ append) ih

theorem sourceLnfDemotionReturn_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {types affected target : Nat}
    (run : SourceLnfDemotionReturnRun layout types affected before target after) : SourceLnfEffectHistory before after := by
  cases run with
  | result collect enumerate allocate loop =>
    exact sourceLnfEffectHistory_trans (sourceLnfNewHeads_effectHistory collect) (.allocate allocate (sourceLnfDemoteList_effectHistory loop))

theorem sourceLnfRehang_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {types moved : Nat} {result : Value}
    (run : SourceLnfRehangRepairRun capture types moved before after result) : SourceLnfEffectHistory before after := by
  cases run with
  | candidateReject unpack collect clear candidates =>
    exact sourceLnfEffectHistory_trans (sourceLnfAffected_effectHistory collect)
      (sourceLnfEffectHistory_trans (sourceLnfClear_effectHistory clear) (sourceLnfCandidatePhase_effectHistory candidates))
  | rootReject unpack collect clear candidates roots =>
    exact sourceLnfEffectHistory_trans (sourceLnfAffected_effectHistory collect)
      (sourceLnfEffectHistory_trans (sourceLnfClear_effectHistory clear)
        (sourceLnfEffectHistory_trans (sourceLnfCandidatePhase_effectHistory candidates) (sourceLnfRootPhase_effectHistory roots)))
  | accepted unpack collect clear candidates roots result =>
    exact sourceLnfEffectHistory_trans (sourceLnfAffected_effectHistory collect)
      (sourceLnfEffectHistory_trans (sourceLnfClear_effectHistory clear)
        (sourceLnfEffectHistory_trans (sourceLnfCandidatePhase_effectHistory candidates)
          (sourceLnfEffectHistory_trans (sourceLnfRootPhase_effectHistory roots) (sourceLnfDemotionReturn_effectHistory result))))

theorem sourceLnfDeletionReject_effectHistory {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments}
    (run : SourceLnfDeletionRejectRun capture args before after) : SourceLnfEffectHistory before after := by
  cases run with
  | irreducible allocate movedRead make repair =>
    exact .allocate allocate (sourceLnfEffectHistory_trans (sourceLnfMake_effectHistory make) (sourceLnfRehang_effectHistory repair))

theorem sourceLnfDeletionReject_oldOwners {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments}
    (live : StorageLive before) (run : SourceLnfDeletionRejectRun capture args before after) :
    ∀ address role, before.owners address = some role → after.owners address = some role :=
  sourceLnfEffectHistory_oldOwners live (sourceLnfDeletionReject_effectHistory run)

theorem sourceLnfDeletionReject_live {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments}
    (live : StorageLive before) (run : SourceLnfDeletionRejectRun capture args before after) : StorageLive after :=
  sourceLnfEffectHistory_live live (sourceLnfDeletionReject_effectHistory run)

theorem sourceLnfDeletionReject_ownedFrame {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments}
    (live : StorageLive before) (run : SourceLnfDeletionRejectRun capture args before after) : StoredRegionFrame before after (fun _ => True) := by
  have heapFrame := sourceLnfDeletionRejectRun_originalFields live run
  have ownerFrame := sourceLnfDeletionReject_oldOwners live run
  intro address role owned member
  obtain ⟨object, typed⟩ := live address role owned
  exact ⟨heapFrame _ _ typed, (ownerFrame _ _ owned).trans owned.symm⟩

theorem sourceLnfDeletionReject_savedMemory {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {snapshot : DfsRestoreInputs}
    (live : StorageLive before) (saved : SnapshotSavedMemory before snapshot)
    (run : SourceLnfDeletionRejectRun capture args before after) : SnapshotSavedMemory after snapshot := by
  have allFrame := sourceLnfDeletionReject_ownedFrame live run
  exact snapshotSavedMemory_privateFrame saved (fun address token owned => allFrame address (.privateStorage token) owned trivial)

end LNF.Reducible.DfsD3
