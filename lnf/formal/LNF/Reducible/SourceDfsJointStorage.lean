module

public import LNF.Reducible.SourceDfsConstructorJoint
public import LNF.Reducible.SourceDfsClockConstruction

public section

/-! Actual Tree-then-two-clock-dictionaries seed on ONE heap. Complete current
    field/child/clock/graph role registries are constructed, rather than separate
    after certificates. Current Jungle/content decoding remains a later layer. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure JointBackendStorage (state : OwnedHeap) (tree children intervals reverse : Nat)
    (graphLayout : GraphSourceLayout N) (root : N) (successors : N → List N) : Prop where
  live : StorageLive state
  fields : TreeFieldRegistry state tree
  children : ChildCellRegistry state (.reference children)
  clock : Nonempty (TimestampStorage state.owners state.heap (.reference intervals) (.reference reverse))
  graph : GraphSourceMemory state graphLayout root successors

theorem jointBackendStorage_allocate {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {address : Nat} {role : StorageRole} {object : Object}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : allocateOwned before address role object = some after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  obtain ⟨clock⟩ := storage.clock
  exact ⟨allocateOwned_live storage.live run, treeFieldRegistry_allocate storage.live storage.fields run,
    childRegistry_afterAllocation storage.live storage.children run,
    ⟨timestampStorage_afterAllocation storage.live clock run⟩,
    graphSource_afterFrame storage.graph (privateStorageFrame_allocation storage.live run)⟩

inductive SourceBackendSeedRun (layout : TreeConstructorLayout) (rootLabel : Int) (check depth : Bool)
    (intervals reverse : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | seed {constructed after : OwnedHeap}
      (tree : SourceTreeConstructorRun layout rootLabel check depth before constructed)
      (clock : EmptyClockConstructionRun constructed intervals reverse after) :
      SourceBackendSeedRun layout rootLabel check depth intervals reverse before after

theorem sourceBackendSeed_projection {heap : Heap} {graphLayout : GraphSourceLayout N} {root : N}
    {successors : N → List N} {after : OwnedHeap} {layout : TreeConstructorLayout} {rootLabel : Int}
    {check depth : Bool} {intervals reverse : Nat}
    (reads : GraphInputReads heap graphLayout root successors)
    (run : SourceBackendSeedRun layout rootLabel check depth intervals reverse (taggedGraphInput heap graphLayout root) after) :
    JointBackendStorage after layout.tree layout.successors intervals reverse graphLayout root successors := by
  cases run with
  | seed tree clock =>
    obtain ⟨fields, live, children, graph⟩ := sourceTreeConstructor_graphJoint reads tree
    have clockStorage := emptyClockConstruction_storage live clock
    cases clock with
    | dictionaries interval rev =>
      have intervalLive := allocateOwned_live live interval
      have intervalFields := treeFieldRegistry_allocate live fields interval
      have intervalChildren := childRegistry_afterAllocation live children interval
      have intervalGraph := graphSource_afterFrame graph (privateStorageFrame_allocation live interval)
      exact ⟨allocateOwned_live intervalLive rev, treeFieldRegistry_allocate intervalLive intervalFields rev,
        childRegistry_afterAllocation intervalLive intervalChildren rev, clockStorage,
        graphSource_afterFrame intervalGraph (privateStorageFrame_allocation intervalLive rev)⟩

end LNF.Reducible.DfsD3
