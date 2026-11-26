module

public import LNF.Reducible.SourceDfsLoopSelection

public section

/-! Current Tree hierarchy transport used inside literal source iterations.
    Every application to source execution derives its frame from actual private,
    clock or fresh-allocation operations; no correct after-memory is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def OwnedTreeFrame (before after : OwnedHeap) : Prop :=
  ∀ address role, before.owners address = some role → role.isTree = true →
    after.heap address = before.heap address ∧ after.owners address = before.owners address

theorem ownedTreeFrame_ofHeapFrame {before : OwnedHeap} {after : Heap}
    (frame : TreeStorageFrame before.owners before.heap after) : OwnedTreeFrame before ⟨after, before.owners⟩ := by
  intro address role owned tree
  exact ⟨frame address role owned tree, rfl⟩

theorem ownedTreeFrame_ofRole {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (foreign : role.isTree = false) (frame : RoleHeapFrame before.owners before.heap after role) :
    OwnedTreeFrame before ⟨after, before.owners⟩ := by
  intro address oldRole owned tree
  have different : oldRole ≠ role := by intro equal; rw [equal, foreign] at tree; cases tree
  exact ⟨frame address oldRole owned different, rfl⟩

theorem ownedTreeFrame_allocation {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) :
    OwnedTreeFrame before after := by
  intro location oldRole owned tree
  exact allocateOwned_old_frame live owned run

theorem ownedTreeFrame_attribute {before after : OwnedHeap} {address : Nat}
    (frame : OwnedTreeFrame before after) (owned : before.owners address = some .treeAttributes) (name : String) :
    readAttribute after.heap (.reference address) name = readAttribute before.heap (.reference address) name := by
  simp only [readAttribute, (frame address .treeAttributes owned rfl).1]

theorem fieldStorageOwner_afterOwnedTreeFrame {before after : OwnedHeap} {treeAddress : Nat} {name : String}
    {role : StorageRole} (frame : OwnedTreeFrame before after) (treeOwned : before.owners treeAddress = some .treeAttributes)
    (owned : FieldStorageOwner before.owners before.heap (.reference treeAddress) name role)
    (treeRole : role.isTree = true) : FieldStorageOwner after.owners after.heap (.reference treeAddress) name role := by
  intro receiver read
  have oldRead := (ownedTreeFrame_attribute frame treeOwned name).symm.trans read
  obtain ⟨address, reference, owner⟩ := owned receiver oldRead
  exact ⟨address, reference, (frame address role owner treeRole).2.trans owner⟩

theorem graphHierarchy_afterOwnedTreeFrame {before after : OwnedHeap} {layout : ChildLayout N}
    {parentAddress : Nat} {root : N} {tree : HybridTree N}
    (memory : GraphHierarchy before layout parentAddress root tree) (frame : OwnedTreeFrame before after) :
    GraphHierarchy after layout parentAddress root tree := by
  have children := memory.hierarchy.children
  have treeFrame := frame layout.tree .treeAttributes children.treeOwned rfl
  have dictionaryFrame := frame layout.dictionary .childDictionary children.dictionaryOwned rfl
  have parentFrame := frame parentAddress .parentDictionary memory.hierarchy.parentOwner rfl
  obtain ⟨entries, order, typed⟩ := children.dictionaryTyped
  have afterChildren : ChildMemory after.owners after.heap layout (encodedChildren layout tree.children) :=
    ⟨(ownedTreeFrame_attribute frame children.treeOwned "succ").trans children.fieldRead,
      ⟨entries, order, dictionaryFrame.1.trans typed⟩,
      fun node => by simpa only [readSubscript, dictionaryFrame.1] using children.cellRead node,
      fun node => (frame (layout.cell node) _ (children.cellsOwned node) rfl).1.trans (children.arrays node),
      treeFrame.2.trans children.treeOwned, dictionaryFrame.2.trans children.dictionaryOwned,
      fun node => (frame (layout.cell node) _ (children.cellsOwned node) rfl).2.trans (children.cellsOwned node)⟩
  obtain ⟨parents, parentOrder, parentTyped⟩ := memory.parentTyped
  refine ⟨⟨afterChildren, (ownedTreeFrame_attribute frame children.treeOwned "pred").trans memory.hierarchy.parentField,
    fun node => by simpa only [readSubscript, parentFrame.1] using memory.hierarchy.parentReads node,
    parentFrame.2.trans memory.hierarchy.parentOwner⟩,
    ⟨parents, parentOrder, parentFrame.1.trans parentTyped⟩, memory.consistent, memory.unique, memory.rootNil, ?_,
    fieldStorageOwner_afterOwnedTreeFrame frame children.treeOwned memory.rootOwner rfl,
    fieldStorageOwner_afterOwnedTreeFrame frame children.treeOwned memory.levelOwner rfl⟩
  intro receiver read
  have oldRead := (ownedTreeFrame_attribute frame children.treeOwned "level").symm.trans read
  obtain ⟨address, reference, owner⟩ := memory.levelOwner receiver oldRead
  obtain ⟨nilAddress, values, keys, nilReference, nilTyped, nonnil⟩ := memory.levelTyped receiver oldRead
  have equal : nilAddress = address := Value.reference.inj (nilReference.symm.trans reference)
  subst nilAddress
  exact ⟨address, values, keys, reference, (frame address .levelDictionary owner rfl).1.trans nilTyped, nonnil⟩

theorem graphHierarchy_afterOptionalTimestamp {before after : OwnedHeap} {layout : ChildLayout N}
    {parentAddress : Nat} {root : N} {tree : HybridTree N} {intervals reverse : Value}
    {node time : Int} {index : Nat} {enabled : Prop}
    (memory : GraphHierarchy before layout parentAddress root tree)
    (storage : TimestampStorage before.owners before.heap intervals reverse)
    (run : OptionalTimestampRun intervals reverse node index time enabled before after) :
    GraphHierarchy after layout parentAddress root tree := by
  cases run with
  | skip disabled => exact memory
  | write enabled run =>
    exact graphHierarchy_afterOwnedTreeFrame memory
      (ownedTreeFrame_ofHeapFrame (timestampHeapRun_tree_frame storage run))

theorem sourceEntryTimestamp_locals [DecidableEq N] {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {state : HybridState N} (node target : N)
    (memory : SourceClockMemory before env layout window state.clock)
    (uRead : env "u" = some (.integer (layout.label node))) (tRead : env "t" = some (.integer (layout.label target)))
    (run : sourceEntryTimestamp before.heap env = some (after, next)) :
    ∀ name, name ≠ "ts" → next name = env name := by
  have pre := (clockEvent_slotRead memory.events node).1
  have targetPre := (clockEvent_slotRead memory.events target).1
  simp [sourceEntryTimestamp, memory.bindings.intervals, uRead, tRead, pre, targetPre, Int.ofNat_le] at run
  by_cases enabled : state.clock.pre node ≥ state.clock.pre target
  · have actual : clockTimestampStatement before.heap env (layout.label node) 0 = some (after, next) := by
      simpa [enabled] using run
    exact clockBlock_environment_frame memory node 0 actual
  · have equal : env = next := (show before.heap = after ∧ env = next by simpa [enabled] using run).2
    subst next
    intro name different
    rfl

theorem sourceExitTimestamp_locals [DecidableEq N] {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {state : HybridState N} (node : N)
    (memory : SourceClockMemory before env layout window state.clock)
    (uRead : env "u" = some (.integer (layout.label node)))
    (run : sourceExitTimestamp before.heap env = some (after, next)) :
    ∀ name, name ≠ "ts" → next name = env name := by
  have post := (clockEvent_slotRead memory.events node).2
  have high := (clockWindow_slotReads memory.ci).2
  simp [sourceExitTimestamp, memory.bindings.intervals, uRead, memory.bindings.ci, post, high, Int.ofNat_le] at run
  by_cases enabled : state.clock.post node ≤ state.clock.windowHigh
  · have actual : clockTimestampStatement before.heap env (layout.label node) 1 = some (after, next) := by
      simpa [enabled] using run
    exact clockBlock_environment_frame memory node 1 actual
  · have equal : env = next := (show before.heap = after ∧ env = next by simpa [enabled] using run).2
    subst next
    intro name different
    rfl

end LNF.Reducible.DfsD3
