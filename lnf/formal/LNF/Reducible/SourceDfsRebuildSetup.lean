module

public import LNF.Reducible.SourceDfsRebuildControl

public section

/-! Literal source/filter/concatenation then initial tuple/list/set setup,
    before Tree and the two empty clock dictionaries. Every object is fresh.
    Filter's readonly control/temporary objects are erased; its computed list,
    source key order, RHS order and resulting object payloads are explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRebuildSetupRun (sources graph allsources stack visited : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | setup {filtered combined tupled stacked after : OwnedHeap} {filterCell tuple : Nat}
      {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
      (sourceRead : before.heap sources = some (.array sourceValues))
      (graphRead : before.heap graph = some (.dictionary entries keys))
      (filterList : allocateOwned before filterCell (.privateStorage 13)
        (.array ((keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer)) = some filtered)
      (concatenate : allocateOwned filtered allsources (.privateStorage 8)
        (.array (sourceValues ++ ((keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer))) = some combined)
      (initialTuple : allocateOwned combined tuple (.privateStorage 12) (.array [.integer 0, .none]) = some tupled)
      (initialStack : allocateOwned tupled stack privateStackRole (.array [.reference tuple]) = some stacked)
      (initialVisited : allocateOwned stacked visited privateVisitedRole (.set []) = some after) :
      SourceRebuildSetupRun sources graph allsources stack visited before after

theorem sourceRebuildSetup_registry {before after : OwnedHeap} {sources graph allsources stack visited : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    StorageLive after ∧ GraphCellRegistry after graph := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have graph1 := graphRegistry_allocate live registry filterList
    have live2 := allocateOwned_live live1 concatenate
    have graph2 := graphRegistry_allocate live1 graph1 concatenate
    have live3 := allocateOwned_live live2 initialTuple
    have graph3 := graphRegistry_allocate live2 graph2 initialTuple
    have live4 := allocateOwned_live live3 initialStack
    have graph4 := graphRegistry_allocate live3 graph3 initialStack
    exact ⟨allocateOwned_live live4 initialVisited, graphRegistry_allocate live4 graph4 initialVisited⟩

theorem sourceEmptySeed_registryMaintained {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {graph intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph := by
  have core := sourceEmptyBackendSeed_core live run
  cases run with
  | seed tree clock =>
    obtain ⟨fields, treeLive, children, frame⟩ := sourceTreeConstructor_joint live tree
    have nextGraph := graphRegistry_privateFrame registry frame
    cases clock with
    | dictionaries interval rev =>
      exact ⟨core, graphRegistry_allocate (allocateOwned_live treeLive interval)
        (graphRegistry_allocate treeLive nextGraph interval) rev⟩

theorem sourceRebuildSetupSeed_maintained {before controls constructed : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    MaintainedBackendStorage constructed layout.tree layout.successors intervals reverse graph := by
  obtain ⟨nextLive, nextGraph⟩ := sourceRebuildSetup_registry live registry setup
  exact sourceEmptySeed_registryMaintained nextLive nextGraph seed

end LNF.Reducible.DfsD3
