module

import LNF.Reducible.SourceCallerHierarchyParentEntry
public import LNF.Reducible.SourceRedSeqDeletionNonTreeFields

public section

/-! Native non-tree deletion from ordinary BEFORE hierarchy representation.
No clock/graph representation or SourceOuterMemory is needed for the early guard. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerDeletionPrepareRun_hierarchyNonTree {N : Type u}
    {before after : OwnedHeap} {children : ChildLayout N} {parentAddress intervals reverse : Nat}
    {source target : N} {tree : HybridTree N}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (memory : HierarchyMemory before children parentAddress tree)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceCallerDeletionPrepareRun children.tree children.dictionary intervals reverse
      (children.label source) (children.label target) before kind moved snapshot after) :
    after = before ∧ moved = none ∧ snapshot = none ∧ kind ≠ .integer 1 := by
  cases run with
  | skipped classify different => exact ⟨rfl,rfl,rfl,different⟩
  | captured classify subtree capture =>
    have actual := sourceCallerClassifyEdge_tree_iff.mp classify
    simp only [sourceTreeParentRead,memory.parentField] at actual
    have equal := Option.some.inj ((memory.parentReads target).symm.trans actual)
    exact False.elim (nonTree (sourceNodeValue_injective children.label children.label_injective
      (by simpa only [sourceNodeValue] using equal)))

theorem sourceDeletionWhole_hierarchyNonTree_fields {N : Type u}
    {before after : OwnedHeap} {children : ChildLayout N} {parentAddress intervals reverse graph pred : Nat}
    {source target : N} {tree : HybridTree N}
    (live : StorageLive before)
    (memory : HierarchyMemory before children parentAddress tree)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionWholeRun children.tree children.dictionary intervals reverse graph pred
      (children.label source) (children.label target) before after) :
    ExistingObjectFrame before.heap after.heap ∧ OwnedTreeFrame before after ∧
      CallerClockPayloadFrame before after := by
  cases run with
  | returned allocateVisited actualField actualRead different =>
    exact ⟨allocateOwned_existingObjects allocateVisited,
      ownedTreeFrame_allocation live allocateVisited,callerClockPayloadFrame_allocate live allocateVisited⟩
  | active allocateVisited actualField actualRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have frame := allocateOwned_existingObjects allocateVisited
    obtain ⟨treeObject,treeTyped⟩ := live _ _ memory.children.treeOwned
    obtain ⟨parentObject,parentTyped⟩ := live _ _ memory.parentOwner
    have field := (existingObjects_attribute frame treeTyped "pred").trans memory.parentField
    have same := Option.some.inj (actualField.symm.trans field)
    rw [same] at actualRead
    have decoded := (existingObjects_subscript frame parentTyped
      (.integer (children.label target))).trans (memory.parentReads target)
    have equal := Option.some.inj (decoded.symm.trans actualRead)
    exact False.elim (nonTree (sourceNodeValue_injective children.label children.label_injective
      (by simpa only [sourceNodeValue] using equal)))

end LNF.Reducible.DfsD3
