module

public import LNF.Reducible.SourceDfsConstructorTypes

public section

/-! Actual default constructor/history derives pointer/scalar/absence and
    parent/reverse type clauses of SourceOuterMemory. Remaining inputs are
    ordinary BEFORE payload reads and Jungle properties, not source interfaces
    or desired AFTER states. Enabled-depth and full history scope stay explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDefaultBackendHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout}
    {check : Bool} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (graphReads : GraphInputReads heap (loopGraphLayout layout) root successors)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) check false layout.intervals layout.reverse
      (taggedGraphInput heap (loopGraphLayout layout) root) constructed)
    (history : JointBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse constructed before)
    (childCells : ∀ node, readSubscript before.heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) =
      some (.reference (layout.children.cell node)))
    (childValues : ∀ node, before.heap (layout.children.cell node) = some (.array (encodedChildren layout.children tree.children node)))
    (parentReads : ∀ node, readSubscript before.heap (.reference layout.parent) (.integer (layout.children.label node)) =
      some (sourceNodeValue layout.children.label (tree.parent node)))
    (consistent : EncodedChildConsistency layout.children tree.parent (encodedChildren layout.children tree.children))
    (unique : UniqueChildLists (encodedChildren layout.children tree.children)) (rootNil : tree.parent root = none)
    (intervalCells : ∀ node, readSubscript before.heap (.reference layout.intervals) (.integer (layout.children.label node)) =
      some (.reference (layout.intervalCell node)))
    (intervalValues : ∀ node, before.heap (layout.intervalCell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)]))
    (reverseRead : ∀ stamp : Nat, readSubscript before.heap (.reference layout.reverse) (.integer stamp) =
      encodedClockNode layout.children.label (clock.reverse stamp))
    (nilOnlyRoot : ∀ node, tree.parent node = none → node = root)
    (bindings : SourceOuterBindings env layout source target) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have childField : readAttribute before.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary) := by
    simpa [constructorAttributes, attributePut, treeAddress, childAddress] using
      sourceBackendHistory_attributeRead seed history "succ"
  have parentField : readAttribute before.heap (.reference layout.children.tree) "pred" = some (.reference layout.parent) := by
    simpa [constructorAttributes, attributePut, treeAddress, parentAddress] using
      sourceBackendHistory_attributeRead seed history "pred"
  have types := sourceBackendHistory_dictionaryTypes seed history
  have parentTyped : ∃ entries order, before.heap layout.parent = some (.dictionary entries order) := by
    simpa [parentAddress] using types.1
  have levelTyped : LevelDictionaryTyped before.heap (.reference layout.children.tree) := by
    simpa [treeAddress] using sourceDefaultBackendHistory_levelTyped seed history
  have rootRead : readAttribute before.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root)) := by
    simpa [treeAddress] using (sourceBackendHistory_scalars seed history).1
  exact sourceBackendHistory_outerMemory treeAddress childAddress graphReads seed history
    ⟨childField, childCells, childValues, parentField, parentReads, parentTyped, consistent, unique, rootNil,
      levelTyped, intervalCells, intervalValues, types.2, reverseRead, rootRead, nilOnlyRoot, bindings⟩

end LNF.Reducible.DfsD3
