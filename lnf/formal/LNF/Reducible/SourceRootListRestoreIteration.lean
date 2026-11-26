module

public import LNF.Reducible.SourceRootListOrderedAddition
public import LNF.Reducible.SourceDfsRestoreTargetData

public section

/-! Actual root-list capture/restore data and current iterator construction.
    Saved roots are ordinary BEFORE reads; probes/legal history still need
    their complete binding. No old-row/bitwise identity or reverse coverage. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem dfsSnapshotReads_rootLabels {state : OwnedHeap} {tree children intervals reverse roots : Nat}
    {label : N → Int} {root : N} {data : DfsSnapshotPayload}
    (memory : RootListNodeMemory state tree roots label root)
    (reads : DfsSnapshotReads state.heap tree children intervals reverse data) : RealNodeValues label root data.roots := by
  obtain ⟨address,field,typed⟩ := reads.rootsData
  have same : address = roots := Value.reference.inj (Option.some.inj (field.symm.trans memory.field))
  subst address
  obtain ⟨values,current,domain⟩ := memory.contents
  have equal : data.roots = values := Object.array.inj (Option.some.inj (typed.symm.trans current))
  simpa only [equal] using domain

theorem sourceDfsSnapshot_rootLabels {before after : OwnedHeap} {tree children intervals reverse roots tuple : Nat}
    {label : N → Int} {root : N} {data : DfsSnapshotPayload} {snapshot : DfsRestoreInputs}
    (memory : RootListNodeMemory before tree roots label root)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    ∃ nodes : List N, after.heap snapshot.roots = some (.array (encodeNodes label nodes)) ∧ ∀ node ∈ nodes, node ≠ root := by
  have contents := sourceDfsSnapshot_contents reads run
  obtain ⟨nodes,encoded,real⟩ := realNodeValues_decoded (dfsSnapshotReads_rootLabels memory reads)
  exact ⟨nodes,by simpa only [encoded] using contents.roots,real⟩

theorem sourceDfsRestore_rootNodeMemory {before after : OwnedHeap}
    {tree children intervals reverse graph childTemporary intervalTemporary : Nat} {label : N → Int} {root : N}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (childUnique : data.childOrder.Nodup) (childComplete : ∀ key, data.children key ≠ none → key ∈ data.childOrder)
    (intervalUnique : data.intervalOrder.Nodup) (intervalComplete : ∀ key, data.intervals key ≠ none → key ∈ data.intervalOrder)
    (mode : SnapshotDepthMode before.heap tree data.level) (real : RealNodeValues label root data.roots)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∃ roots, RootListNodeMemory after tree roots label root := by
  have result := sourceDfsRestore_targetData storage saved contents childUnique childComplete intervalUnique intervalComplete mode run
  have current := sourceDfsRestore_maintained storage run
  obtain ⟨roots,field,typed⟩ := result.1.rootsData
  exact ⟨roots,field,treeFieldRegistry_readOwner (role := .rootChildren) current.core.fields (by decide) field,⟨data.roots,typed,real⟩⟩

theorem sourceDeletionSubtree_rootNodeMemory {before after : OwnedHeap} {tree children intervals reverse graph roots vc : Nat}
    {label : N → Int} {root : N} {target : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : RootListNodeMemory before tree roots label root)
    (run : SourceDeletionSubtreeRun tree target before vc after) : RootListNodeMemory after tree roots label root := by
  have frame := sourceCallerSubtree_existingFrame run
  obtain ⟨entries,order,treeTyped⟩ := storage.core.fields.attributes
  obtain ⟨values,typed,domain⟩ := memory.contents
  have history := sourceDeletionSubtree_history (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) run
  exact ⟨(existingObjects_attribute frame treeTyped "root_succ").trans memory.field,
    maintainedHistory_oldOwners storage history _ _ memory.owned,⟨values,(frame roots _ typed).trans typed,domain⟩⟩

theorem sourceDeletionIteratorSource_rootMemory {state : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {candidates : Bool} {receiver : Value}
    (children : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads state.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute state.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (memory : RootListNodeMemory state layout.tree roots layout.label root)
    (source : deletionIteratorSource candidates state.heap layout.tree graph reverse vc (layout.label node) = some (receiver,false)) :
    ∃ nodes : List N, sourceRebuildIterable state.heap receiver = some (encodeNodes layout.label nodes) := by
  obtain ⟨nodes,typed,real⟩ := rootListNodeMemory_decoded memory
  exact sourceDeletionIteratorSource_native_contents children graphReads rootRead memory.field typed source

theorem sourceDeletionIteratorCreate_rootMemory {before after : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {candidates : Bool} {cursor : Value}
    (children : ChildMemory before.owners before.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (memory : RootListNodeMemory before layout.tree roots layout.label root)
    (reverseLabels : ReverseNodeLabels before.heap reverse layout.label)
    (run : SourceDeletionIteratorCreateRun candidates layout.tree graph reverse vc (layout.label node) before cursor after) :
    DeletionCursorDecoding after.heap cursor layout.label reverse := by
  obtain ⟨nodes,typed,real⟩ := rootListNodeMemory_decoded memory
  exact sourceDeletionIteratorCreate_decoding children graphReads rootRead memory.field typed reverseLabels run

theorem sourceDeletionCreatedNext_rootMemory {before created : OwnedHeap} {after : Heap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph intervals reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {candidates : Bool} {cursor : Value} {child : Int}
    (children : ChildMemory before.owners before.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (memory : RootListNodeMemory before layout.tree roots layout.label root)
    (reverseLabels : ReverseNodeLabels before.heap reverse layout.label)
    (create : SourceDeletionIteratorCreateRun candidates layout.tree graph reverse vc (layout.label node) before cursor created)
    (next : SourceDeletionNextRun intervals reverse cursor created.heap (some child) after) :
    ∃ decoded, layout.label decoded = child :=
  sourceDeletionCursorNext_decoded (sourceDeletionIteratorCreate_rootMemory children graphReads rootRead memory reverseLabels create) next

end LNF.Reducible.DfsD3
