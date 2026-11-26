module

public import LNF.Reducible.SourceTreeConstructorConsistency
import LNF.Reducible.SourceDfsInitClock
import LNF.Reducible.SourceDfsSnapshotRun

public section

/-! Native initial six-field snapshot data from the executed default DFS
constructor and clock allocations. No semantic Jungle or after-read premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def initialDfsSnapshotPayload : DfsSnapshotPayload where
  children := fun key => if key = 0 then some [] else none
  childOrder := [0]
  parents := fun key => if key = 0 then some .none else none
  parentOrder := [0]
  roots := []
  level := none
  intervals := fun key => if key = 0 then some [.integer 1, .integer 2] else none
  intervalOrder := [0]
  reverse := initReverseEntries
  reverseOrder := [1, 2]

theorem sourceInitDfs_snapshotReads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse before after) :
    DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse
      initialDfsSnapshotPayload := by
  cases run with
  | initializeRun tree clock =>
    have frame := sourceInitClock_existingFrame clock
    obtain ⟨order, attrs⟩ := sourceTreeConstructor_attributes tree
    have attrsAfter := (frame _ _ attrs).trans attrs
    have pointers := sourceTreeConstructor_pointerReads tree
    obtain ⟨_, _, parents, roots, _⟩ := sourceTreeConstructor_payloads tree
    obtain ⟨clockCell, clockDict, reverseDict⟩ := sourceInitClock_payloads clock
    refine ⟨⟨_, order, attrsAfter⟩,
      snapshotDictionaryLists_existingFrame (sourceTreeConstructor_childParentConsistency tree).1 frame,
      by simp [initialDfsSnapshotPayload], ?_,
      ⟨layout.parents, (existingObjects_attribute frame attrs "pred").trans pointers.2.1,
        (frame _ _ parents).trans parents⟩,
      ⟨layout.rootChildren, (existingObjects_attribute frame attrs "root_succ").trans pointers.2.2.1,
        (frame _ _ roots).trans roots⟩,
      (existingObjects_attribute frame attrs "use_depth").trans (sourceTreeConstructor_scalars tree).2.2,
      ?_, by simp [initialDfsSnapshotPayload], ?_, reverseDict⟩
    · intro key present
      by_cases same : key = 0
      · simp [initialDfsSnapshotPayload, same]
      · exact False.elim (present (by simp [initialDfsSnapshotPayload, same]))
    · apply snapshotDictionaryLists_ofRaw clockDict
      · intro key
        by_cases same : key = 0 <;> simp [initIntervalEntries, initialDfsSnapshotPayload, same]
      · intro key value row
        by_cases same : key = 0
        · have reference : value = .reference cell := by
            simpa only [initIntervalEntries, same, ite_true, Option.some.injEq] using row.symm
          exact ⟨cell, [.integer 1, .integer 2], reference, clockCell,
            by simp [initialDfsSnapshotPayload, same]⟩
        · simp [initIntervalEntries, same] at row
    · intro key present
      by_cases same : key = 0
      · simp [initialDfsSnapshotPayload, same]
      · exact False.elim (present (by simp [initialDfsSnapshotPayload, same]))

theorem sourceInitDfs_nextSnapshot_contents {before initialized captured : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    {snapshot : DfsRestoreInputs}
    (seed : SourceInitDfsRun layout cell intervals reverse before initialized)
    (capture : SourceDfsSnapshotRun layout.tree layout.successors intervals reverse
      initialized snapshot tuple captured) :
    DfsSnapshotContents captured.heap snapshot initialDfsSnapshotPayload ∧
      captured.heap tuple = some (.array (snapshotTupleValues snapshot)) := by
  exact ⟨sourceDfsSnapshot_contents (sourceInitDfs_snapshotReads seed) capture,
    sourceDfsSnapshot_tupleContents capture⟩

end LNF.Reducible.DfsD3
