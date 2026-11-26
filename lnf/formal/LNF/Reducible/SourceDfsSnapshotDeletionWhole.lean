module

public import LNF.Reducible.SourceDfsSnapshotDeletionLoop

public section

/-! Complete literal top-level deletion protects saved payloads. Its visited,
    subtree work set, window and each hybrid stack/cursor are ACTUALLY allocated;
    later owners come from source-produced history, never after certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotArrayExtend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {values : List Value}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : deletionArrayExtend before.heap address values = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [deletionArrayExtend, typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [← run]
  exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem sourceDeletionSubtreeLoop_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph visit vc : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (visitOwner : before.owners visit = some (.privateStorage 23)) (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionSubtreeLoopRun tree visit vc before after) : SnapshotPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @step before after popped added extended node dictionary array values pop add field lookup typed extend tail ih =>
    have f1 := snapshotArrayPop_frame visitOwner (by simp [SnapshotPayloadRegion]) pop
    have s1 := maintainedStorage_array storage (rebuildArrayPop_mutation pop)
    have f2 := snapshotNativeSet_frame (before := ⟨popped, before.owners⟩) vcOwner (by simp [SnapshotPayloadRegion]) add
    have setHistory := sourceNativeGraphSetRun_history (before := ⟨popped, before.owners⟩) (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) add
    have s2 := maintainedHistory_projection s1 setHistory
    have f3 := snapshotArrayExtend_frame (before := ⟨added, before.owners⟩) visitOwner (by simp [SnapshotPayloadRegion]) extend
    have s3 := maintainedStorage_array s2 (deletionArrayExtend_mutation extend)
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans f3 (ih s3 visitOwner vcOwner)))

theorem sourceDeletionSubtree_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat} {target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionSubtreeRun tree target before vc after) : SnapshotPayloadFrame before after := by
  cases run with
  | call allocateVisit allocateVc loop =>
    have f1 := snapshotPayloadFrame_allocate storage.core.live allocateVisit
    have s1 := maintainedStorage_allocate storage allocateVisit
    have f2 := snapshotPayloadFrame_allocate s1.core.live allocateVc
    have s2 := maintainedStorage_allocate s1 allocateVc
    have visitOwner := (allocateOwned_old_frame s1.core.live (allocateOwned_new_role allocateVisit).1 allocateVc).2.trans (allocateOwned_new_role allocateVisit).1
    have vcOwner := (allocateOwned_new_role allocateVc).1
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (sourceDeletionSubtreeLoop_snapshotFrame s2 visitOwner vcOwner loop))

theorem sourceDeletionSubtree_vcOwner {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat} {target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionSubtreeRun tree target before vc after) : after.owners vc = some (.privateStorage 24) := by
  cases run with
  | call allocateVisit allocateVc loop =>
    have s1 := maintainedStorage_allocate storage allocateVisit
    have s2 := maintainedStorage_allocate s1 allocateVc
    exact maintainedHistory_oldOwners s2 (sourceDeletionSubtreeLoop_history loop) _ _ (allocateOwned_new_role allocateVc).1

theorem sourceDeletionOuterWhile_snapshotFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target time : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionOuterWhileRun tree children intervals reverse graph pred ci vc visited source target time trigger root before after) : SnapshotPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step lengthRead positive hybrid tail ih =>
    have first := sourceDeletionHybrid_snapshotFrame storage succField ciOwner vcOwner visitedOwner hybrid
    have effect := sourceDeletionHybrid_effect storage hybrid
    have current := deletionEffect_storage storage effect
    exact snapshotPayloadFrame_trans first (ih current (deletionEffect_succField storage succField effect)
      (effect.2 _ _ ciOwner) (effect.2 _ _ vcOwner) (effect.2 _ _ visitedOwner))

theorem sourceDeletionWhole_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) : SnapshotPayloadFrame before after := by
  cases run with
  | returned allocateVisited parentField parentRead nonTree => exact snapshotPayloadFrame_allocate storage.core.live allocateVisited
  | active allocateVisited parentField parentRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have f1 := snapshotPayloadFrame_allocate storage.core.live allocateVisited
    have s1 := maintainedStorage_allocate storage allocateVisited
    have field1 := sourcePrimitiveHistory_succField storage succField (.allocate allocateVisited (.done _))
    have f2 := sourceTreeRemoveEdge_snapshotFrame s1 field1 remove
    have h2 := sourceTreeRemoveEdge_history s1 remove
    have s2 := maintainedHistory_projection s1 h2
    have field2 := sourcePrimitiveHistory_succField s1 field1 h2
    have f3 := sourceDeletionSubtree_snapshotFrame s2 subtreeRun
    have h3 := sourceDeletionSubtree_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) subtreeRun
    have s3 := maintainedHistory_projection s2 h3
    have field3 := sourcePrimitiveHistory_succField s2 field2 h3
    have vcOwner := sourceDeletionSubtree_vcOwner s2 subtreeRun
    have beforeSubtree := maintainedBackendHistory_trans h2 h3
    have visitedOwner := maintainedHistory_oldOwners s1 beforeSubtree _ _ (allocateOwned_new_role allocateVisited).1
    have f4 := snapshotPayloadFrame_allocate s3.core.live allocateWindow
    have h4 : MaintainedBackendHistory tree children intervals reverse graph _ _ := .allocate allocateWindow (.done _)
    have s4 := maintainedHistory_projection s3 h4
    have field4 := sourcePrimitiveHistory_succField s3 field3 h4
    have ciOwner := (allocateOwned_new_role allocateWindow).1
    have nextVc := maintainedHistory_oldOwners s3 h4 _ _ vcOwner
    have nextVisited := maintainedHistory_oldOwners s3 h4 _ _ visitedOwner
    have f5 := sourceLocateNextTrigger_snapshotFrame s4 field4 selector
    have h5 := sourceLocateNextTrigger_maintainedHistory s4 selector
    have s5 := maintainedHistory_projection s4 h5
    have owners := maintainedHistory_oldOwners s4 h5
    have f6 := sourceDeletionOuterWhile_snapshotFrame s5 (sourcePrimitiveHistory_succField s4 field4 h5)
      (owners _ _ ciOwner) (owners _ _ nextVc) (owners _ _ nextVisited) loop
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans f3
      (snapshotPayloadFrame_trans f4 (snapshotPayloadFrame_trans f5 f6))))

theorem sourceDeletionWhole_snapshotContents {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat} {source target : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceDeletionWhole_snapshotFrame storage succField run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

end LNF.Reducible.DfsD3
