module

public import LNF.Reducible.SourceDfsMaintainedInit

public section

/-! Construct current SourceOuterMemory from actual init, domain/payload changes
    and optionally the literal all-six-field restore. Only current BEFORE-call
    data/Jungle reads remain inputs. Initial graph has no chosen vertex domain.
    Default depth is explicit; enabled-level and full source-history acceptance
    are still whole-D3 review clauses. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure SourceDefaultPayloadReads (layout : SourceLoopLayout N) (root source target : N)
    (heap : Heap) (env : Environment) (tree : HybridTree N) (clock : HybridClock N) : Prop where
  childCells : ∀ node, readSubscript heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) =
    some (.reference (layout.children.cell node))
  childValues : ∀ node, heap (layout.children.cell node) = some (.array (encodedChildren layout.children tree.children node))
  parentReads : ∀ node, readSubscript heap (.reference layout.parent) (.integer (layout.children.label node)) =
    some (sourceNodeValue layout.children.label (tree.parent node))
  consistent : EncodedChildConsistency layout.children tree.parent (encodedChildren layout.children tree.children)
  unique : UniqueChildLists (encodedChildren layout.children tree.children)
  rootNil : tree.parent root = none
  intervalCells : ∀ node, readSubscript heap (.reference layout.intervals) (.integer (layout.children.label node)) =
    some (.reference (layout.intervalCell node))
  intervalValues : ∀ node, heap (layout.intervalCell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)])
  reverseRead : ∀ stamp : Nat, readSubscript heap (.reference layout.reverse) (.integer stamp) =
    encodedClockNode layout.children.label (clock.reverse stamp)
  nilOnlyRoot : ∀ node, tree.parent node = none → node = root
  bindings : SourceOuterBindings env layout source target

theorem defaultPayload_outerReads {layout : SourceLoopLayout N} {root source target : N} {state : OwnedHeap}
    {constructor : TreeConstructorLayout} {check : Bool} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (attributes : ∃ order, state.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) check false) order))
    (parentType : ∃ entries order, state.heap constructor.parents = some (.dictionary entries order))
    (reverseType : ∃ entries order, state.heap layout.reverse = some (.dictionary entries order))
    (reads : SourceDefaultPayloadReads layout root source target state.heap env tree clock) :
    SourceOuterReads layout root source target state.heap env tree clock := by
  obtain ⟨order, typed⟩ := attributes
  have observe : ∀ name, readAttribute state.heap (.reference layout.children.tree) name =
      constructorAttributes constructor (layout.children.label root) check false name := by
    intro name
    simp [← treeAddress, readAttribute, typed]
  have childField : readAttribute state.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary) := by
    simp [observe, constructorAttributes, attributePut, childAddress]
  have parentField : readAttribute state.heap (.reference layout.children.tree) "pred" = some (.reference layout.parent) := by
    simp [observe, constructorAttributes, attributePut, parentAddress]
  have levelType : LevelDictionaryTyped state.heap (.reference layout.children.tree) := by
    intro receiver read
    have absent : readAttribute state.heap (.reference layout.children.tree) "level" = none := by
      simp [observe, constructorAttributes, attributePut]
    rw [absent] at read
    cases read
  have rootRead : readAttribute state.heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root)) := by
    simp [observe, constructorAttributes, attributePut]
  exact ⟨childField, reads.childCells, reads.childValues, parentField, reads.parentReads,
    by simpa [parentAddress] using parentType, reads.consistent, reads.unique, reads.rootNil, levelType,
    reads.intervalCells, reads.intervalValues, reverseType, reads.reverseRead, rootRead, reads.nilOnlyRoot, reads.bindings⟩

theorem sourceInitDfs_currentOuterMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse
      (taggedNativeGraph heap layout.graph) constructed)
    (history : MaintainedBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have storage := maintainedStorage_currentJoint (sourceInitDfs_maintainedHistory nativeReads seed history) rfl graphReads
  rw [treeAddress, childAddress] at storage
  have attrs : ∃ order, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) order) := by
    simpa [rootLabel] using sourceInitDfs_historyAttributes seed history
  have types := sourceInitDfs_historyDictionaryTypes seed history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attrs types.1 types.2 reads)

theorem sourceInitDfs_currentRestoreOuterMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before state : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse
      (taggedNativeGraph heap layout.graph) constructed)
    (history : MaintainedBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (restore : SourceDfsRestoreRun constructor.tree constructor.successors layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary before state)
    (reads : SourceDefaultPayloadReads layout root source target state.heap env tree clock) :
    SourceOuterMemory layout root source target successors state env tree clock := by
  have storage := sourceDfsRestore_projection
    (maintainedStorage_currentJoint (sourceInitDfs_maintainedHistory nativeReads seed history) rfl graphReads) restore
  rw [treeAddress, childAddress] at storage
  obtain ⟨order, initialAttrs⟩ := sourceInitDfs_historyAttributes seed history
  have attrs : ∃ order, state.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) order) := by
    exact ⟨order, by simpa [rootLabel] using (sourceDfsRestore_attributeFrame initialAttrs restore).trans initialAttrs⟩
  have types := sourceInitDfs_historyDictionaryTypes seed history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attrs
      (sourceDfsRestore_dictionaryType types.1 restore) (sourceDfsRestore_dictionaryType types.2 restore) reads)

end LNF.Reducible.DfsD3
