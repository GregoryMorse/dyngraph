module

public import LNF.Reducible.SourceDfsSnapshotDeletionPrimitives

public section

/-! Actual entry/pending statements produce payload frames AND cursor metadata.
    Each iter store uses the cursor owner produced by source iterator creation.
    Later frame/clock/private owners derive actual preceding effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem deletionEffect_succField {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (effect : DeletionStorageEffect tree children intervals reverse graph before after) :
    readAttribute after.heap (.reference tree) "succ" = some (.reference children) := by
  obtain ⟨entries, order, typed⟩ := storage.core.fields.attributes
  simpa only [readAttribute, sourceMaintainedHistory_attributeFrame storage typed effect.1] using succField

theorem deletionNoniterWrite_protect {before : OwnedHeap} {after : Heap} {frames : List Nat} {frame : Nat} {name : String} {value : Value}
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames) (different : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference frame) name value = some after) :
    SnapshotPayloadFrame before ⟨after, before.owners⟩ ∧ DeletionCursorMemory ⟨after, before.owners⟩ frames :=
  ⟨snapshotStringWrite_frame (memory.owned frame member) run, deletionCursorMemory_noniterWrite memory different run⟩

theorem sourceDeletionEnteredTail_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph vc : Nat}
    {mode : Bool} {node : Int} {cursor : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (vcOwner : before.owners vc = some (.privateStorage 24))
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) : SnapshotPayloadFrame before after := by
  cases run with
  | tree falseMode iterator => exact sourceDeletionIteratorCreate_snapshotFrame storage.core.live iterator
  | graph trueMode remove field capture clear iterator =>
    have first := snapshotNativeSet_frame vcOwner (by simp [SnapshotPayloadRegion]) remove
    have history := sourceNativeGraphSetRun_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) remove
    have current := maintainedHistory_projection storage history
    have second := sourceDeletionClear_snapshotFrame current (sourcePrimitiveHistory_succField storage succField history) clear
    have clearHistory := sourceDeletionClear_history current clear
    have third := sourceDeletionIteratorCreate_snapshotFrame (maintainedHistory_projection current clearHistory).core.live iterator
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourceDeletionEnteredTail_cursorOwner {before after : OwnedHeap} {tree graph reverse vc : Nat} {mode : Bool} {node : Int} {cursor : Value}
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) :
    ∀ address, cursor = .reference address → after.owners address = some (.privateStorage 21) := by
  have produced : ∃ address, cursor = .reference address ∧ after.owners address = some (.privateStorage 21) := by
    cases run with
    | tree falseMode iterator => exact sourceDeletionIteratorCreate_cursorOwner iterator
    | graph trueMode remove field capture clear iterator => exact sourceDeletionIteratorCreate_cursorOwner iterator
  obtain ⟨address, reference, owned⟩ := produced
  intro location equal
  have same := Value.reference.inj (reference.symm.trans equal)
  simpa [same] using owned

theorem sourceDeletionEntry_protect {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node time nextTime : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (privateMemory : DeletionPrivateMemory before ci vc visited stack)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | ready => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | enter read clock membership storeMode tail storeIterator =>
    have first := sourceDeletionEnterClock_snapshotFrame storage privateMemory.visitedOwned clock
    have h1 := sourceDeletionEnterClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have p1 := deletionPrivateMemory_owners privateMemory (maintainedHistory_oldOwners storage h1)
    have m1 := deletionCursorMemory_primitives storage memory h1
    have second := deletionNoniterWrite_protect m1 member (by decide) storeMode
    have h2 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m1.owned frame member) storeMode
    have s2 := deletionEffect_storage s1 h2
    have field2 := deletionEffect_succField s1 field1 h2
    have third := sourceDeletionEnteredTail_snapshotFrame s2 field2 p1.vcOwned tail
    have h3 := sourceDeletionEnteredTail_history s2 tail
    have m3 := deletionCursorMemory_primitives s2 second.2 h3
    have fourth := snapshotStringWrite_frame (m3.owned frame member) storeIterator
    have finalMemory := deletionCursorMemory_stringWrite m3 (fun _ => sourceDeletionEnteredTail_cursorOwner tail) storeIterator
    exact ⟨snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second.1 (snapshotPayloadFrame_trans third fourth)), finalMemory⟩

theorem sourceDeletionPending_protect {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc ci frame : Nat} {source target time : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (ciOwner : before.owners ci = some privateWindowRole)
    (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after frames := by
  cases run with
  | none => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | different read clear triggerRead unequal => exact deletionNoniterWrite_protect memory member (by decide) clear
  | @lastChild cleared finalHeap child read clear triggerRead empty highWrite =>
    have first := deletionNoniterWrite_protect memory member (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have current := deletionEffect_storage storage effect
    have second := snapshotArraySet_frame (before := ⟨cleared, before.owners⟩) ciOwner (by simp [SnapshotPayloadRegion, privateWindowRole]) highWrite
    have finalMemory := deletionCursorMemory_primitives current first.2 (.array (arraySet_mutation highWrite) (.done _))
    exact ⟨snapshotPayloadFrame_trans first.1 second, finalMemory⟩
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := deletionNoniterWrite_protect memory member (by decide) clear
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) clear
    have s1 := deletionEffect_storage storage h1
    have second := sourceLocateNextTrigger_snapshotFrame s1 (deletionEffect_succField storage succField h1) selector
    have h2 := sourceLocateNextTrigger_maintainedHistory s1 selector
    have m2 := deletionCursorMemory_primitives s1 first.2 h2
    have third := deletionNoniterWrite_protect m2 member (by decide) storeTrigger
    have fourth := deletionNoniterWrite_protect third.2 member (by decide) storeRoot
    exact ⟨snapshotPayloadFrame_trans first.1 (snapshotPayloadFrame_trans second (snapshotPayloadFrame_trans third.1 fourth.1)), fourth.2⟩

end LNF.Reducible.DfsD3
