module

public import LNF.Reducible.SourceDfsJointHistory

public section

/-! Derive the complete current outer-call interface from joint source history
    and ordinary BEFORE-call payload/Jungle reads. No owners, live storage,
    source interface or desired AFTER-call state are supplied in these reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure SourceOuterReads (layout : SourceLoopLayout N) (root source target : N)
    (heap : Heap) (env : Environment) (tree : HybridTree N) (clock : HybridClock N) : Prop where
  childField : readAttribute heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary)
  childCells : ∀ node, readSubscript heap (.reference layout.children.dictionary) (.integer (layout.children.label node)) =
    some (.reference (layout.children.cell node))
  childValues : ∀ node, heap (layout.children.cell node) = some (.array (encodedChildren layout.children tree.children node))
  parentField : readAttribute heap (.reference layout.children.tree) "pred" = some (.reference layout.parent)
  parentReads : ∀ node, readSubscript heap (.reference layout.parent) (.integer (layout.children.label node)) =
    some (sourceNodeValue layout.children.label (tree.parent node))
  parentTyped : ∃ entries order, heap layout.parent = some (.dictionary entries order)
  consistent : EncodedChildConsistency layout.children tree.parent (encodedChildren layout.children tree.children)
  unique : UniqueChildLists (encodedChildren layout.children tree.children)
  rootNil : tree.parent root = none
  levelTyped : LevelDictionaryTyped heap (.reference layout.children.tree)
  intervalCells : ∀ node, readSubscript heap (.reference layout.intervals) (.integer (layout.children.label node)) =
    some (.reference (layout.intervalCell node))
  intervalValues : ∀ node, heap (layout.intervalCell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)])
  reverseTyped : ∃ entries order, heap layout.reverse = some (.dictionary entries order)
  reverseRead : ∀ stamp : Nat, readSubscript heap (.reference layout.reverse) (.integer stamp) =
    encodedClockNode layout.children.label (clock.reverse stamp)
  rootRead : readAttribute heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root))
  nilOnlyRoot : ∀ node, tree.parent node = none → node = root
  bindings : SourceOuterBindings env layout source target

theorem jointBackendStorage_outerMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (storage : JointBackendStorage state layout.children.tree layout.children.dictionary layout.intervals layout.reverse
      (loopGraphLayout layout) root successors)
    (reads : SourceOuterReads layout root source target state.heap env tree clock) :
    SourceOuterMemory layout root source target successors state env tree clock := by
  have children := childMemory_from_registry storage.children reads.childField reads.childCells reads.childValues storage.fields.owned
  obtain ⟨parentAddress, reference, owner⟩ := storage.fields.fields "pred" .parentDictionary (by decide) _ reads.parentField
  have same : layout.parent = parentAddress := Value.reference.inj reference
  have parentOwner : state.owners layout.parent = some .parentDictionary := by simpa [same] using owner
  have fields := treeFieldRegistry_sourceFields storage.fields
  exact ⟨storage.live,
    ⟨⟨children, reads.parentField, reads.parentReads, parentOwner⟩, reads.parentTyped, reads.consistent,
      reads.unique, reads.rootNil, reads.levelTyped, fields.2.2.2, fields.2.2.1⟩,
    ⟨storage.clock, reads.intervalCells, reads.intervalValues, reads.reverseTyped, reads.reverseRead⟩,
    storage.graph, reads.rootRead, reads.nilOnlyRoot, reads.bindings⟩

theorem sourceBackendHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout}
    {check depth : Bool} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (graphReads : GraphInputReads heap (loopGraphLayout layout) root successors)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) check depth layout.intervals layout.reverse
      (taggedGraphInput heap (loopGraphLayout layout) root) constructed)
    (history : JointBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse constructed before)
    (reads : SourceOuterReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have storage := sourceBackendHistory_projection graphReads seed history
  rw [treeAddress, childAddress] at storage
  exact jointBackendStorage_outerMemory storage reads

variable {V : Type u}

theorem sourceHistory_nonAdopting_allFields [DecidableEq V] {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {check depth : Bool}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (graphReads : GraphInputReads heap (loopGraphLayout layout) none successors)
    (seed : SourceBackendSeedRun constructor (layout.children.label none) check depth layout.intervals layout.reverse
      (taggedGraphInput heap (loopGraphLayout layout) none) constructed)
    (history : JointBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse constructed before)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nonAdoption : sourceTreeParentRead after.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some y))) ≠ some (.integer (layout.children.label (some x)))) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) :=
  sourceInsertionLiteral_nonAdopting_allFields
    (sourceBackendHistory_outerMemory treeAddress childAddress graphReads seed history reads) parents pre post run nonAdoption

theorem sourceHistory_nonTree_allFields {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {check depth : Bool}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (graphReads : GraphInputReads heap (loopGraphLayout layout) none successors)
    (seed : SourceBackendSeedRun constructor (layout.children.label none) check depth layout.intervals layout.reverse
      (taggedGraphInput heap (loopGraphLayout layout) none) constructed)
    (history : JointBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse constructed before)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (nonTree : ¬ J.realTreeEdge x y)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) :=
  sourceDeletionLiteral_nonTree_allFields
    (sourceBackendHistory_outerMemory treeAddress childAddress graphReads seed history reads) parents nonTree run

end LNF.Reducible.DfsD3
