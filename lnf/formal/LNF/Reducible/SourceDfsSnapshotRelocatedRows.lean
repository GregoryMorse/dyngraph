module

public import LNF.Reducible.SourceDfsGraphRestoreComposition

public section

/-! Restored list rows may have fresh addresses. Recover their saved semantic
contents from the two native payload views; never assume unchanged row identity
or desired AFTER reads. Parent and reverse dictionaries retain saved values. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem snapshotDictionaryLists_relocateRow {before after : Heap} {address oldCell : Nat}
    {data : Int → Option (List Value)} {order : List Int} {key : Int} {values : List Value}
    (old : SnapshotDictionaryLists before address data order)
    (current : SnapshotDictionaryLists after address data order)
    (reference : readSubscript before (.reference address) (.integer key) = some (.reference oldCell))
    (array : before oldCell = some (.array values)) :
    ∃ cell, readSubscript after (.reference address) (.integer key) = some (.reference cell) ∧
      after cell = some (.array values) := by
  have entry : snapshotStoredEntries before address key = some (.reference oldCell) := by
    simpa only [readSubscript, old.typed] using reference
  obtain ⟨cell, saved, same, typed, payload⟩ := old.cells key (.reference oldCell) entry
  have cellSame : oldCell = cell := Value.reference.inj same
  rw [← cellSame] at typed
  have valuesSame : saved = values := Object.array.inj (Option.some.inj (typed.symm.trans array))
  rw [valuesSame] at payload
  have present : data key ≠ none := by rw [payload]; exact Option.some_ne_none _
  cases lookup : snapshotStoredEntries after address key with
  | none => exact False.elim (present ((current.absent key).mp lookup))
  | some value =>
    obtain ⟨fresh, actual, ref, currentArray, actualPayload⟩ := current.cells key value lookup
    have actualSame : actual = values := Option.some.inj (actualPayload.symm.trans payload)
    exact ⟨fresh, by simp [readSubscript, current.typed, lookup, ref], by simpa [actualSame] using currentArray⟩

/-- Same semantic children, parent and complete clock; only native row cells
are reselected. This is a current-read result, not yet full outer memory. -/
@[expose] def RestoredOuterRows (layout : SourceLoopLayout N) (tree : HybridTree N)
    (clock : HybridClock N) (heap : Heap) : Prop :=
  (∃ childCell : N → Nat, ∀ node,
    readSubscript heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) =
      some (.reference (childCell node)) ∧
    heap (childCell node) = some (.array (encodedChildren layout.children tree.children node))) ∧
  (∃ intervalCell : N → Nat, ∀ node,
    readSubscript heap (.reference layout.intervals) (.integer (layout.children.label node)) =
      some (.reference (intervalCell node)) ∧
    heap (intervalCell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)])) ∧
  (∀ node, readSubscript heap (.reference layout.parent) (.integer (layout.children.label node)) =
    some (sourceNodeValue layout.children.label (tree.parent node))) ∧
  (∀ stamp : Nat, readSubscript heap (.reference layout.reverse) (.integer stamp) =
    encodedClockNode layout.children.label (clock.reverse stamp))

theorem dfsSnapshotReads_relocatedOuterRows {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {data : DfsSnapshotPayload}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (old : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (current : DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (treeFrame : after.heap layout.children.tree = before.heap layout.children.tree) :
    RestoredOuterRows layout tree clock after.heap := by
  classical
  have children : ∀ node, ∃ cell,
      readSubscript after.heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) = some (.reference cell) ∧
      after.heap cell = some (.array (encodedChildren layout.children tree.children node)) := by
    intro node
    exact snapshotDictionaryLists_relocateRow old.childrenData current.childrenData
      (memory.hierarchy.hierarchy.children.cellRead node) (memory.hierarchy.hierarchy.children.arrays node)
  have intervals : ∀ node, ∃ cell,
      readSubscript after.heap (.reference layout.intervals) (.integer (layout.children.label node)) = some (.reference cell) ∧
      after.heap cell = some (.array [.integer (clock.pre node), .integer (clock.post node)]) := by
    intro node
    exact snapshotDictionaryLists_relocateRow old.intervalData current.intervalData
      (memory.events.cellRead node) (memory.events.cells node)
  let childCell := fun node => Classical.choose (children node)
  have childReads := fun node => Classical.choose_spec (children node)
  let intervalCell := fun node => Classical.choose (intervals node)
  have intervalReads := fun node => Classical.choose_spec (intervals node)
  refine ⟨⟨childCell, fun node => ⟨(childReads node).1, (childReads node).2⟩⟩,
    ⟨intervalCell, fun node => ⟨(intervalReads node).1, (intervalReads node).2⟩⟩, ?_, ?_⟩
  · obtain ⟨oldParent, oldField, oldTyped⟩ := old.parentsData
    obtain ⟨newParent, newField, newTyped⟩ := current.parentsData
    have oldSame : oldParent = layout.parent := Value.reference.inj (Option.some.inj
      (oldField.symm.trans memory.hierarchy.hierarchy.parentField))
    have newFieldOld : readAttribute before.heap (.reference layout.children.tree) "pred" = some (.reference newParent) := by
      simpa only [readAttribute, treeFrame] using newField
    have newSame : newParent = layout.parent := Value.reference.inj (Option.some.inj
      (newFieldOld.symm.trans memory.hierarchy.hierarchy.parentField))
    rw [oldSame] at oldTyped
    rw [newSame] at newTyped
    intro node
    simpa only [readSubscript, newTyped, oldTyped] using memory.hierarchy.hierarchy.parentReads node
  · intro stamp
    simpa only [loopClockLayout, readSubscript, current.reverseData, old.reverseData] using memory.events.reverseRead stamp

end LNF.Reducible.DfsD3
