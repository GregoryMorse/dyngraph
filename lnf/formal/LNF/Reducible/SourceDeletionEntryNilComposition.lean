module

public import LNF.Reducible.SourceDeletionEntryParentNil

public section

/-! Complete literal ready/enter branch: visited/clock, mode write, actual
    clear/iterator and iterator write. All current source metadata derives;
    original BEFORE semantic children and actual private roles stay explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem visitedInsert_ownedTreeFrame {before : OwnedHeap} {after : Heap} {visited : Nat} {node : Int}
    (owned : before.owners visited = some privateVisitedRole)
    (run : visitedInsert before.heap (.reference visited) (.integer node) = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  have actual := run
  cases typed : before.heap visited <;> simp [visitedInsert,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact ownedTreeFrame_ofRole rfl (visitedInsert_roleFrame typed owned actual)

theorem sourceDeletionEnterClock_ownedTreeFrame {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat} {node time nextTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) : OwnedTreeFrame before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := visitedInsert_ownedTreeFrame owned visit
    have current := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨timestamps⟩ := current.core.clock
    exact nodeClock_ownedTreeFrame_trans first (optionalTimestamp_ownedTreeFrame timestamps clock)

theorem privateFrameWrite_ownedTreeFrame {before : OwnedHeap} {after : Heap} {frame : Nat} {name : String} {value : Value}
    (owned : before.owners frame = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference frame) name value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨entries,order,typed⟩ := stringKeyWrite_beforeType run
  exact ownedTreeFrame_ofRole rfl (stringKeyWrite_roleFrame typed owned run)

universe u
variable {N : Type u}

theorem sourceDeletionEntry_hierarchy_parentNil [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph ci vc visited frame : Nat} {root node : N} {tree : HybridTree N} {time nextTime : Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (nilParents : ParentNilContents before.heap parents (layout.label root))
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (vcOwned : before.owners vc = some (.privateStorage 24))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (frameOwned : before.owners frame = some privateFrameRole)
    (run : SourceDeletionEntryRun layout.tree intervals reverse graph ci vc visited frame (layout.label node) time before nextTime after) :
    ∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧ ParentNilContents after.heap parents (layout.label root) := by
  cases run with
  | ready read notNone => exact ⟨tree,memory,nilParents⟩
  | @enter clocked iterated marked afterHeap nextTime mode cursor read clock membership storeMode tail storeIterator =>
    have clockFrame := sourceDeletionEnterClock_ownedTreeFrame storage visitedOwned clock
    have clockEffect := sourceDeletionEnterClock_effect storage clock
    have first := graphHierarchy_afterOwnedTreeFrame memory clockFrame
    have firstNil := parentNilContents_ownedTreeFrame nilParents memory.hierarchy.parentOwner clockFrame
    have firstRoot := (ownedTreeFrame_attribute clockFrame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have firstStorage := deletionEffect_storage storage clockEffect
    have modeFrame := privateFrameWrite_ownedTreeFrame (clockEffect.2 _ _ frameOwned) storeMode
    have second := graphHierarchy_afterOwnedTreeFrame first modeFrame
    have secondNil := parentNilContents_privateWrite firstNil storeMode
    have secondRoot := (ownedTreeFrame_attribute modeFrame first.hierarchy.children.treeOwned "virtual_root").trans firstRoot
    have modeEffect := deletionEffect_privateWrite (tree := layout.tree) (children := layout.dictionary) (intervals := intervals)
      (reverse := reverse) (graph := graph) (clockEffect.2 _ _ frameOwned) storeMode
    have secondStorage := deletionEffect_storage firstStorage modeEffect
    have vcCurrent := modeEffect.2 _ _ (clockEffect.2 _ _ vcOwned)
    obtain ⟨resultTree,current,currentNil⟩ := sourceDeletionEnteredTail_hierarchy_parentNil secondStorage second secondNil secondRoot vcCurrent tail
    have tailEffect := deletionEffect_primitives secondStorage (sourceDeletionEnteredTail_history secondStorage tail)
    have finalFrame := privateFrameWrite_ownedTreeFrame (tailEffect.2 _ _ (modeEffect.2 _ _ (clockEffect.2 _ _ frameOwned))) storeIterator
    exact ⟨resultTree,graphHierarchy_afterOwnedTreeFrame current finalFrame,parentNilContents_privateWrite currentNil storeIterator⟩

end LNF.Reducible.DfsD3
