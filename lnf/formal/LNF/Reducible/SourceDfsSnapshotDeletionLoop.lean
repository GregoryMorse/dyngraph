module

public import LNF.Reducible.SourceDfsSnapshotDeletionStack

public section

/-! Complete finite deletion body/while/callee saved payload composition.
    Current cursor and stack owners are OUTPUTS of preceding literal steps.
    Generic history is used for metadata/attribute reads, not payload equality. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionBody_protect {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time : Int}
    {frames : List Nat} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | @yield frame rest entered pending advanced finalState node child nextTime cursor newFrame length frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_protect storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := sourceDeletionPending_protect s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := sourceDeletionNext_snapshotFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := sourceDeletionCandidate_protect s3 (sourcePrimitiveHistory_succField s2 field2 h3) p3.stackOwned m3 member candidate
    exact ⟨snapshotPayloadFrame_trans first.1 (snapshotPayloadFrame_trans second.1 (snapshotPayloadFrame_trans third fourth.1)), fourth.2⟩
  | @exhausted frame rest entered pending advanced finalState node nextTime cursor result length frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_protect storage succField privateMemory memory member entry
    have h1 := sourceDeletionEntry_effect storage (memory.owned _ member) entry
    have s1 := deletionEffect_storage storage h1
    have field1 := deletionEffect_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory h1.2
    have second := sourceDeletionPending_protect s1 field1 p1.ciOwned first.2 member childReturn
    have h2 := sourceDeletionPending_effect s1 (first.2.owned _ member) childReturn
    have s2 := deletionEffect_storage s1 h2
    have p2 := deletionPrivateMemory_owners p1 h2.2
    have third := sourceDeletionNext_snapshotFrame (fun address reference => second.2.iterators _ member address (by simpa [reference] using iterator)) next
    have h3 := sourceDeletionNext_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) next
    have s3 := maintainedHistory_projection s2 h3
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have p3 := deletionPrivateMemory_owners p2 (maintainedHistory_oldOwners s2 h3)
    have fourth := sourceDeletionFinish_protect s3 p3 (by simpa [frameList] using m3) finish
    exact ⟨snapshotPayloadFrame_trans first.1 (snapshotPayloadFrame_trans second.1 (snapshotPayloadFrame_trans third fourth.1)), fourth.2⟩

theorem sourceDeletionWhile_snapshotFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time finalTime : Int}
    {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : SnapshotPayloadFrame before after := by
  induction run with
  | empty => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | resume body tail ih =>
    have first := sourceDeletionBody_protect storage succField privateMemory memory body
    have effect := (sourceDeletionBody_effect storage memory.owned body).1
    have current := deletionEffect_storage storage effect
    have privateNext := deletionPrivateMemory_owners privateMemory effect.2
    exact snapshotPayloadFrame_trans first.1 (ih current (deletionEffect_succField storage succField effect) privateNext first.2)
  | returned body => exact (sourceDeletionBody_protect storage succField privateMemory memory body).1

theorem sourceDeletionInitialStack_snapshotFrame {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame stack : Nat}
    (live : StorageLive before) (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : SnapshotPayloadFrame before after := by
  cases run with
  | start allocateFrame allocateStack =>
    exact snapshotPayloadFrame_trans (snapshotPayloadFrame_allocate live allocateFrame)
      (snapshotPayloadFrame_allocate (allocateOwned_live live allocateFrame) allocateStack)

theorem sourceDeletionInitialStack_stackOwner {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame stack : Nat}
    (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : after.owners stack = some (.privateStorage 22) := by
  cases run with
  | start allocateFrame allocateStack => exact (allocateOwned_new_role allocateStack).1

theorem sourceDeletionHybrid_snapshotFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target node time finalTime : Int}
    {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole) (vcOwner : before.owners vc = some (.privateStorage 24))
    (visitedOwner : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : SnapshotPayloadFrame before after := by
  cases run with
  | call start loop =>
    have first := sourceDeletionInitialStack_snapshotFrame storage.core.live start
    have history := sourceDeletionInitialStack_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) start
    have current := maintainedHistory_projection storage history
    have owners := maintainedHistory_oldOwners storage history
    have privateMemory : DeletionPrivateMemory _ ci vc visited _ :=
      ⟨owners _ _ ciOwner, owners _ _ vcOwner, owners _ _ visitedOwner, sourceDeletionInitialStack_stackOwner start⟩
    have frameMemory := sourceDeletionInitialStack_cursorMemory storage start
    exact snapshotPayloadFrame_trans first (sourceDeletionWhile_snapshotFrame current (sourcePrimitiveHistory_succField storage succField history) privateMemory frameMemory loop)

end LNF.Reducible.DfsD3
