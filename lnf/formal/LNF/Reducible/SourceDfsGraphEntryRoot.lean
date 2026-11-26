module

public import LNF.Reducible.SourceDfsClockWindow

public section

/-! Graph entry cannot be the virtual root for a real insertion target.
    This follows from actual parent-walk reads and maintained root-None,
    so the reverse-comprehension branch is unnecessary for this D3 execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem nilRoot_ancestor_false (parent : N → Option N) (root target : N)
    (rootNil : parent root = none) (realTarget : target ≠ root) :
    TreeAncestorRun parent target (some root) false := by
  exact .miss (Ne.symm realTarget) (by simpa [rootNil] using (TreeAncestorRun.nil (parent := parent) (target := target)))

theorem ancestor_true_notRoot (parent : N → Option N) (root target node : N)
    (rootNil : parent root = none) (realTarget : target ≠ root)
    (run : TreeAncestorRun parent target (some node) true) : node ≠ root := by
  intro atRoot
  subst node
  have forbidden := treeAncestorRun_false parent target root (nilRoot_ancestor_false parent root target rootNil realTarget)
  obtain ⟨current, equal, path⟩ := treeAncestorRun_true parent target (some root) run
  have same : root = current := Option.some.inj equal
  exact forbidden (same ▸ path)

theorem graphHierarchy_target_notRoot {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root source target : N} {tree : HybridTree N} (memory : GraphHierarchy state layout parentAddress root tree)
    (parentRead : tree.parent target = some source) : target ≠ root := by
  intro atRoot
  rw [atRoot, memory.rootNil] at parentRead
  cases parentRead

theorem actualGraphEntry_notRoot {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root source target node : N} {tree : HybridTree N} (memory : GraphHierarchy state layout parentAddress root tree)
    (parentRead : tree.parent target = some source)
    (guard : HeapTreeAncestorRun state.heap (.reference layout.tree) (.integer (layout.label target))
      (.integer (layout.label node)) true) : node ≠ root := by
  have logical := heapTreeAncestorRun_parent (hierarchyParentMemory memory.hierarchy) target (some node) true guard
  exact ancestor_true_notRoot tree.parent root target node memory.rootNil (graphHierarchy_target_notRoot memory parentRead) logical

@[expose] def graphSnapshotNonRoot (heap : Heap) (tree node : Value) : Option Bool := do
  let root ← readAttribute heap tree "virtual_root"
  compareValues .unequal node root

theorem actualGraphEntry_snapshotBranch {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root source target node : N} {tree : HybridTree N} (memory : GraphHierarchy state layout parentAddress root tree)
    (parentRead : tree.parent target = some source)
    (rootRead : readAttribute state.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (guard : HeapTreeAncestorRun state.heap (.reference layout.tree) (.integer (layout.label target))
      (.integer (layout.label node)) true) :
    graphSnapshotNonRoot state.heap (.reference layout.tree) (.integer (layout.label node)) = some true := by
  have different : layout.label node ≠ layout.label root := fun same => actualGraphEntry_notRoot memory parentRead guard (layout.label_injective same)
  simp [graphSnapshotNonRoot, rootRead, compareValues, different]

end LNF.Reducible.DfsD3
