module

public import LNF.Reducible.SourceDeletionParentNilPrimitives

public section

/-! Literal deletion live-array clear derives each selected encoded child and
    next hierarchy from actual removal. No all-children-cleared/final-tree or
    returned decoder certificate; captured address and BEFORE hierarchy only. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDeletionClear_childDecoded {state : OwnedHeap} {layout : ChildLayout N} {tree : HybridTree N}
    {node : N} {address index : Nat} {child : Int}
    (memory : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children))
    (captured : address = layout.cell node)
    (read : readSubscript state.heap (.reference address) (.integer index) = some (.integer child)) :
    ∃ removed : N, removed ∈ tree.children node ∧ layout.label removed = child := by
  have typed : state.heap address = some (.array (encodedChildren layout tree.children node)) := by simpa [captured] using memory.arrays node
  have selection : (encodedChildren layout tree.children node)[index]? = some (.integer child) := by
    simpa [readSubscript,typed] using read
  have member : .integer child ∈ encodedChildren layout tree.children node := List.mem_of_getElem? selection
  change Value.integer child ∈ (tree.children node).map (fun current => Value.integer (layout.label current)) at member
  obtain ⟨removed,member,equal⟩ := List.mem_map.mp member
  exact ⟨removed,member,Value.integer.inj equal⟩

theorem sourceDeletionClear_hierarchy_parentNil [DecidableEq N] {before : OwnedHeap} {after : Heap}
    {layout : ChildLayout N} {parents address index : Nat} {root node : N} {tree : HybridTree N}
    (memory : GraphHierarchy before layout parents root tree)
    (nilParents : ParentNilContents before.heap parents (layout.label root))
    (captured : address = layout.cell node)
    (run : SourceDeletionClearRun layout.tree (layout.label node) (layout.label root) address index before.heap after) :
    ∃ result : HybridTree N, GraphHierarchy ⟨after,before.owners⟩ layout parents root result ∧
      ParentNilContents after parents (layout.label root) := by
  generalize actual : before.heap = heap at run
  induction run generalizing before tree with
  | @done index heap values typed exhausted =>
    cases before with
    | mk beforeHeap owners =>
      change beforeHeap = heap at actual
      subst beforeHeap
      exact ⟨tree,memory,nilParents⟩
  | @step index heap middle after child read remove tail ih =>
    have currentRead : readSubscript before.heap (.reference address) (.integer index) = some (.integer child) := by simpa [actual] using read
    obtain ⟨removed,member,label⟩ := sourceDeletionClear_childDecoded memory.hierarchy.children captured currentRead
    have currentRemove : SourceDefaultTreeRemoveEdgeRun before.heap layout.tree (layout.label node) (layout.label removed) (layout.label root) middle := by
      simpa [actual,label] using remove
    have writes : TreeRemoveWriteRun before.heap (.reference layout.tree) (layout.label node) (layout.label removed) (layout.label root) middle := by
      cases currentRemove with
      | returned body depthFalse checkFalse => exact .run body (.done _)
    have next := graphHierarchy_afterRemove memory node removed middle writes
    have nextNil := sourceTreeRemoveEdge_parentNil memory nilParents currentRemove
    exact ih (before := ⟨middle,before.owners⟩) next nextNil rfl

theorem sourceDeletionClear_captured_parentNil [DecidableEq N] {before : OwnedHeap} {after : Heap}
    {layout : ChildLayout N} {parents address : Nat} {root node : N} {tree : HybridTree N}
    (memory : GraphHierarchy before layout parents root tree)
    (nilParents : ParentNilContents before.heap parents (layout.label root))
    (capture : ChildIteratorCapture before.heap (.reference layout.tree) (layout.label node) address)
    (run : SourceDeletionClearRun layout.tree (layout.label node) (layout.label root) address 0 before.heap after) :
    ∃ result : HybridTree N, GraphHierarchy ⟨after,before.owners⟩ layout parents root result ∧
      ParentNilContents after parents (layout.label root) :=
  sourceDeletionClear_hierarchy_parentNil memory nilParents (childIteratorCapture_address memory.hierarchy.children node address capture) run

end LNF.Reducible.DfsD3
