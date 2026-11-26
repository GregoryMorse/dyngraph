module

public import LNF.Reducible.SourceDfsRestoreRun

public section

/-! Actual constructor/history followed by the complete literal restore derives
    the current outer-call storage/interface. Current payload/Jungle observations
    are ordinary BEFORE the NEXT backend call; no old snapshot correspondence or
    correct AFTER restore/ownership/interface certificate is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceHistoryRestore_projection {heap : Heap} {graphLayout : GraphSourceLayout N} {root : N}
    {successors : N → List N} {constructed before after : OwnedHeap} {layout : TreeConstructorLayout} {rootLabel : Int}
    {check depth : Bool} {intervals reverse childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (reads : GraphInputReads heap graphLayout root successors)
    (seed : SourceBackendSeedRun layout rootLabel check depth intervals reverse (taggedGraphInput heap graphLayout root) constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed before)
    (restore : SourceDfsRestoreRun layout.tree layout.successors intervals reverse snapshot childTemporary intervalTemporary before after) :
    JointBackendStorage after layout.tree layout.successors intervals reverse graphLayout root successors :=
  sourceDfsRestore_projection (sourceBackendHistory_projection reads seed history) restore

theorem sourceHistoryRestore_attributes {initial constructed before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse initial constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed before)
    (restore : SourceDfsRestoreRun layout.tree layout.successors intervals reverse snapshot childTemporary intervalTemporary before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout root check depth) order) := by
  obtain ⟨order, typed⟩ := sourceBackendHistory_attributes seed history
  exact ⟨order, (sourceDfsRestore_attributeFrame typed restore).trans typed⟩

theorem sourceHistoryRestore_attributeRead {initial constructed before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse initial constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed before)
    (restore : SourceDfsRestoreRun layout.tree layout.successors intervals reverse snapshot childTemporary intervalTemporary before after)
    (name : String) : readAttribute after.heap (.reference layout.tree) name = constructorAttributes layout root check depth name := by
  obtain ⟨order, typed⟩ := sourceHistoryRestore_attributes seed history restore
  simp [readAttribute, typed]

theorem sourceHistoryRestore_dictionaryTypes {initial constructed before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse initial constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed before)
    (restore : SourceDfsRestoreRun layout.tree layout.successors intervals reverse snapshot childTemporary intervalTemporary before after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  obtain ⟨parent, rev⟩ := sourceBackendHistory_dictionaryTypes seed history
  exact ⟨sourceDfsRestore_dictionaryType parent restore, sourceDfsRestore_dictionaryType rev restore⟩

theorem sourceHistoryRestore_defaultOuterMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before state : OwnedHeap} {constructor : TreeConstructorLayout} {check : Bool}
    {childTemporary intervalTemporary : Nat} {snapshot : DfsRestoreInputs}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (graphReads : GraphInputReads heap (loopGraphLayout layout) root successors)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) check false layout.intervals layout.reverse
      (taggedGraphInput heap (loopGraphLayout layout) root) constructed)
    (history : JointBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse constructed before)
    (restore : SourceDfsRestoreRun constructor.tree constructor.successors layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary before state)
    (childCells : ∀ node, readSubscript state.heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) =
      some (.reference (layout.children.cell node)))
    (childValues : ∀ node, state.heap (layout.children.cell node) = some (.array (encodedChildren layout.children tree.children node)))
    (parentReads : ∀ node, readSubscript state.heap (.reference layout.parent) (.integer (layout.children.label node)) =
      some (sourceNodeValue layout.children.label (tree.parent node)))
    (consistent : EncodedChildConsistency layout.children tree.parent (encodedChildren layout.children tree.children))
    (unique : UniqueChildLists (encodedChildren layout.children tree.children)) (rootNil : tree.parent root = none)
    (intervalCells : ∀ node, readSubscript state.heap (.reference layout.intervals) (.integer (layout.children.label node)) =
      some (.reference (layout.intervalCell node)))
    (intervalValues : ∀ node, state.heap (layout.intervalCell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)]))
    (reverseRead : ∀ stamp : Nat, readSubscript state.heap (.reference layout.reverse) (.integer stamp) =
      encodedClockNode layout.children.label (clock.reverse stamp))
    (nilOnlyRoot : ∀ node, tree.parent node = none → node = root)
    (bindings : SourceOuterBindings env layout source target) :
    SourceOuterMemory layout root source target successors state env tree clock := by
  have storage := sourceHistoryRestore_projection graphReads seed history restore
  rw [treeAddress, childAddress] at storage
  have childField : readAttribute state.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary) := by
    simpa [constructorAttributes, attributePut, treeAddress, childAddress] using sourceHistoryRestore_attributeRead seed history restore "succ"
  have parentField : readAttribute state.heap (.reference layout.children.tree) "pred" = some (.reference layout.parent) := by
    simpa [constructorAttributes, attributePut, treeAddress, parentAddress] using sourceHistoryRestore_attributeRead seed history restore "pred"
  have types := sourceHistoryRestore_dictionaryTypes seed history restore
  have parentTyped : ∃ entries order, state.heap layout.parent = some (.dictionary entries order) := by
    simpa [parentAddress] using types.1
  have levelTyped : LevelDictionaryTyped state.heap (.reference layout.children.tree) := by
    intro receiver read
    have absent : readAttribute state.heap (.reference layout.children.tree) "level" = none := by
      simpa [constructorAttributes, attributePut, treeAddress] using sourceHistoryRestore_attributeRead seed history restore "level"
    rw [absent] at read
    cases read
  have rootRead : readAttribute state.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root)) := by
    simpa [constructorAttributes, attributePut, treeAddress] using sourceHistoryRestore_attributeRead seed history restore "virtual_root"
  exact jointBackendStorage_outerMemory storage
    ⟨childField, childCells, childValues, parentField, parentReads, parentTyped, consistent, unique, rootNil,
      levelTyped, intervalCells, intervalValues, types.2, reverseRead, rootRead, nilOnlyRoot, bindings⟩

end LNF.Reducible.DfsD3
