module

public import LNF.Reducible.SourceDfsLiteralDeletionFrame

public section

/-! Graph arguments are ordinary typed BEFORE reads, with no ownership input.
    A logical annotation is constructed on the existing graph heap. All later
    Tree/clock fresh allocations start from this heap and derive separation.
    This is not a physical allocator/ABI/tag representation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure GraphInputReads (heap : Heap) (layout : GraphSourceLayout N) (root : N)
    (successors : N → List N) : Prop where
  dictionary : ∃ entries order, heap layout.dictionary = some (.dictionary entries order)
  cellRead : ∀ node, node ≠ root → readSubscript heap (.reference layout.dictionary) (.integer (layout.label node)) =
    some (.reference (layout.cell node))
  sets : ∀ node, node ≠ root → heap (layout.cell node) = some (.set (encodeNodes layout.label (successors node)))
  realChildren : ∀ node, node ≠ root → ∀ child ∈ successors node, child ≠ root

@[expose] noncomputable def graphInputOwners (layout : GraphSourceLayout N) (root : N) : StorageOwners := by
  classical
  exact fun address => if address = layout.dictionary then some graphDictionaryRole else
    if ∃ node, node ≠ root ∧ layout.cell node = address then some graphSuccessorRole else none

@[expose] noncomputable def taggedGraphInput (heap : Heap) (layout : GraphSourceLayout N) (root : N) : OwnedHeap :=
  ⟨heap, graphInputOwners layout root⟩

theorem graphInput_set_notDictionary {heap : Heap} {layout : GraphSourceLayout N} {root : N}
    {successors : N → List N} (reads : GraphInputReads heap layout root successors)
    (node : N) (nonRoot : node ≠ root) : layout.cell node ≠ layout.dictionary := by
  intro same
  obtain ⟨entries, order, dictionary⟩ := reads.dictionary
  have set := reads.sets node nonRoot
  rw [same, dictionary] at set
  cases set

theorem graphInput_tags_constructed {heap : Heap} {layout : GraphSourceLayout N} {root : N}
    {successors : N → List N} (reads : GraphInputReads heap layout root successors) :
    StorageLive (taggedGraphInput heap layout root) ∧
      GraphSourceMemory (taggedGraphInput heap layout root) layout root successors := by
  classical
  have live : StorageLive (taggedGraphInput heap layout root) := by
    intro address role owned
    dsimp [taggedGraphInput, graphInputOwners] at owned
    split at owned
    · rename_i same
      subst address
      obtain ⟨entries, order, dictionary⟩ := reads.dictionary
      exact ⟨.dictionary entries order, dictionary⟩
    · split at owned
      · rename_i found
        obtain ⟨node, nonRoot, equal⟩ := found
        exact ⟨.set (encodeNodes layout.label (successors node)), by simpa [taggedGraphInput, equal] using reads.sets node nonRoot⟩
      · cases owned
  refine ⟨live, ⟨by simp [taggedGraphInput, graphInputOwners], reads.dictionary, reads.cellRead, reads.sets, ?_, reads.realChildren⟩⟩
  intro node nonRoot
  have separate := graphInput_set_notDictionary reads node nonRoot
  simp [taggedGraphInput, graphInputOwners, separate, show ∃ other, other ≠ root ∧ layout.cell other = layout.cell node from ⟨node, nonRoot, rfl⟩]

end LNF.Reducible.DfsD3
