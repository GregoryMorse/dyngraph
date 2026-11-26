module

public import LNF.Reducible.SourceDfsGraphHierarchy

public section

/-! Literal list iterator over the captured LIVE child-array reference. Each
    read uses the current heap at the cursor index; advance occurs before the
    remove call, which can shrink the same array. No all-children-cleared or
    unchanged-list/output-tree premise is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def TargetEdgeFrame (before after : HybridTree N) (target : N) : Prop :=
  after.parent target = before.parent target ∧
    ∀ node, target ∈ after.children node ↔ target ∈ before.children node

theorem targetEdgeFrame_refl (tree : HybridTree N) (target : N) : TargetEdgeFrame tree tree target :=
  ⟨rfl, fun _ => Iff.rfl⟩

theorem targetEdgeFrame_trans {before middle after : HybridTree N} {target : N}
    (first : TargetEdgeFrame before middle target) (last : TargetEdgeFrame middle after target) :
    TargetEdgeFrame before after target :=
  ⟨last.1.trans first.1, fun node => (last.2 node).trans (first.2 node)⟩

theorem removeNodeChildren_other_member [DecidableEq N] (children : N → List N)
    (root source removed target node : N) (different : target ≠ removed) :
    target ∈ removeNodeChildren children root source removed node ↔ target ∈ children node := by
  by_cases virtual : source = root
  · simp [removeNodeChildren, virtual]
  · by_cases atSource : node = source <;> by_cases atRoot : node = root <;>
      simp [removeNodeChildren, virtual, changedNodeChildren, atSource, atRoot, Ne.symm virtual,
        List.mem_erase_of_ne different, different]

theorem addNodeChildren_other_member [DecidableEq N] (children : N → List N)
    (root source added target node : N) (different : target ≠ added) :
    target ∈ addNodeChildren children root source added node ↔ target ∈ children node := by
  by_cases virtual : source = root
  · simp [addNodeChildren, virtual]
  · by_cases atSource : node = source <;> by_cases atRoot : node = root <;>
      simp [addNodeChildren, virtual, changedNodeChildren, atSource, atRoot, Ne.symm virtual,
        List.mem_erase_of_ne different, different]

theorem removedHierarchy_targetFrame [DecidableEq N] (tree : HybridTree N)
    (root source removed target : N) (different : target ≠ removed) :
    TargetEdgeFrame tree (removedHierarchy tree root source removed) target := by
  exact ⟨by simp [removedHierarchy, changedParent, different],
    fun node => removeNodeChildren_other_member tree.children root source removed target node different⟩

theorem reparentedHierarchy_targetFrame [DecidableEq N] (tree : HybridTree N)
    (root oldParent source added target : N) (different : target ≠ added) :
    TargetEdgeFrame tree (reparentedHierarchy tree root oldParent source added) target := by
  refine ⟨by simp [reparentedHierarchy, changedParent, different], ?_⟩
  intro node
  exact (addNodeChildren_other_member (removeNodeChildren tree.children root oldParent added)
    root source added target node different).trans
    (removeNodeChildren_other_member tree.children root oldParent added target node different)

theorem graphRemove_notTarget {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree)
    (source target node removed : N) (targetParent : tree.parent target = some source)
    (notSource : node ≠ source) (after : Heap)
    (run : TreeRemoveWriteRun state.heap (.reference layout.tree) (layout.label node)
      (layout.label removed) (layout.label root) after) : target ≠ removed := by
  intro same
  have parent := graphRemove_parentRead before node removed after run
  rw [← same, targetParent] at parent
  exact notSource (Option.some.inj parent.symm)

inductive ChildIteratorCapture (heap : Heap) (tree : Value) (node : Int) (address : Nat) : Prop where
  | capture {dictionary : Value}
      (fieldRead : readAttribute heap tree "succ" = some dictionary)
      (cellRead : readSubscript heap dictionary (.integer node) = some (.reference address)) :
      ChildIteratorCapture heap tree node address

theorem childIteratorCapture_address {state : OwnedHeap} {layout : ChildLayout N} {tree : HybridTree N}
    (memory : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children))
    (node : N) (address : Nat)
    (capture : ChildIteratorCapture state.heap (.reference layout.tree) (layout.label node) address) :
    address = layout.cell node := by
  cases capture with
  | capture fieldRead cellRead =>
    have dictionaryEqual := Option.some.inj (fieldRead.symm.trans memory.fieldRead)
    rw [dictionaryEqual] at cellRead
    exact Value.reference.inj (Option.some.inj (cellRead.symm.trans (memory.cellRead node)))

inductive HeapMutableClearRun [DecidableEq N] (layout : ChildLayout N) (root node : N) (address : Nat) :
    Nat → OwnedHeap → HybridTree N → OwnedHeap → HybridTree N → Prop where
  | done (index : Nat) (state : OwnedHeap) (tree : HybridTree N) {values : List Value}
      (array : state.heap address = some (.array values)) (exhausted : values.length ≤ index) :
      HeapMutableClearRun layout root node address index state tree state tree
  | step {index : Nat} {before after : OwnedHeap} {tree result : HybridTree N} {removed : N} {middle : Heap}
      (read : readSubscript before.heap (.reference address) (.integer index) = some (.integer (layout.label removed)))
      (remove : TreeRemoveWriteRun before.heap (.reference layout.tree) (layout.label node)
        (layout.label removed) (layout.label root) middle)
      (rest : HeapMutableClearRun layout root node address (index + 1) ⟨middle, before.owners⟩
        (removedHierarchy tree root node removed) after result) :
      HeapMutableClearRun layout root node address index before tree after result

theorem heapMutableClear_selection [DecidableEq N] {layout : ChildLayout N} {node : N} {address index : Nat}
    {before : OwnedHeap} {tree : HybridTree N} {removed : N}
    (memory : ChildMemory before.owners before.heap layout (encodedChildren layout tree.children))
    (captured : address = layout.cell node)
    (read : readSubscript before.heap (.reference address) (.integer index) = some (.integer (layout.label removed))) :
    (tree.children node)[index]? = some removed := by
  exact encoded_arraySelection layout.label_injective (captured ▸ memory.arrays node) read

theorem heapMutableClear_preserves [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root source target node : N} {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (live : StorageLive before) (memory : GraphHierarchy before layout parentAddress root tree)
    (targetParent : tree.parent target = some source) (notSource : node ≠ source)
    (captured : address = layout.cell node)
    (run : HeapMutableClearRun layout root node address index before tree after result) :
    StorageLive after ∧ GraphHierarchy after layout parentAddress root result ∧
      TargetEdgeFrame tree result target ∧ ClockStorageFrame before.owners before.heap after.heap ∧
      after.owners = before.owners := by
  induction run with
  | done => exact ⟨live, memory, targetEdgeFrame_refl _ _, clockStorageFrame_refl _ _, rfl⟩
  | @step index before after tree result removed middle read remove rest ih =>
    have different := graphRemove_notTarget memory source target node removed targetParent notSource middle remove
    have one := removedHierarchy_targetFrame tree root node removed target different
    have next := graphHierarchy_afterRemove memory node removed middle remove
    have nextLive := treeRemoveWrite_storageLive live remove
    have nextParent : (removedHierarchy tree root node removed).parent target = some source := one.1.trans targetParent
    have clock := treeRemoveWrite_clockFrame memory.hierarchy.children root node removed memory.rootOwner
      (graphHierarchy_parentOwner memory) memory.levelOwner remove
    obtain ⟨lastLive, lastMemory, lastTarget, lastClock, owners⟩ := ih nextLive next nextParent
    exact ⟨lastLive, lastMemory, targetEdgeFrame_trans one lastTarget,
      clockStorageFrame_trans clock lastClock, owners⟩

theorem heapMutableClear_captured_preserves [DecidableEq N] {layout : ChildLayout N} {parentAddress : Nat}
    {root source target node : N} {address : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (live : StorageLive before) (memory : GraphHierarchy before layout parentAddress root tree)
    (targetParent : tree.parent target = some source) (notSource : node ≠ source)
    (capture : ChildIteratorCapture before.heap (.reference layout.tree) (layout.label node) address)
    (run : HeapMutableClearRun layout root node address 0 before tree after result) :
    StorageLive after ∧ GraphHierarchy after layout parentAddress root result ∧
      TargetEdgeFrame tree result target ∧ ClockStorageFrame before.owners before.heap after.heap ∧
      after.owners = before.owners :=
  heapMutableClear_preserves live memory targetParent notSource
    (childIteratorCapture_address memory.hierarchy.children node address capture) run

end LNF.Reducible.DfsD3
