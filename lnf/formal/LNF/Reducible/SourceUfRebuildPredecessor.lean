module

public import LNF.Reducible.SourceUfRebuildDfsStorage
import LNF.Reducible.SourceDfsSnapshotGraphPayload
import LNF.Reducible.SourceRebuildFirstRootPop

public section

/-! An arbitrary existing graph registry survives actual DFS execution.
    Shared successor/predecessor sets and aliased graph dictionaries are allowed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem arrayStore_registry {before after : OwnedHeap}
    {target dictionary cell : Nat} {role cellRole : StorageRole} {key : Int} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (owned : before.owners target = some role)
    (dictDifferent : graphDictionaryRole ≠ role) (setDifferent : graphSuccessorRole ≠ role)
    (run : OwnedArrayStoreRun before (.reference target) key cell cellRole values after) :
    GraphCellRegistry after dictionary := by
  cases run with
  | store allocate assign =>
    have next := graphRegistry_allocate live registry allocate
    have owner := (allocateOwned_old_frame live owned allocate).2.trans owned
    obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType assign
    exact graphRegistry_roleFrame next (dictionaryWrite_roleFrame typed owner assign) dictDifferent setDifferent

theorem maintainedHistory_otherGraphRegistry {before after : OwnedHeap}
    {tree children intervals reverse graph dictionary : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before dictionary)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    GraphCellRegistry after dictionary := by
  induction run with
  | done => exact registry
  | allocate head tail ih =>
    exact ih (maintainedStorage_allocate storage head) (graphRegistry_allocate storage.core.live registry head)
  | childStore head tail ih =>
    exact ih (maintainedStorage_childStore storage head)
      (arrayStore_registry storage.core.live registry (childRegistry_dictionaryOwned storage.core.children)
        (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole]) head)
  | intervalStore head tail ih =>
    obtain ⟨clock⟩ := storage.core.clock
    have owned : _ := clock.intervalOwned
    rw [← Value.reference.inj clock.intervalReference] at owned
    exact ih (maintainedStorage_intervalStore storage head)
      (arrayStore_registry storage.core.live registry owned
        (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole]) head)
  | array head tail ih => exact ih (maintainedStorage_array storage head) (graphRegistry_array registry head)
  | set head tail ih => exact ih (maintainedStorage_set storage head) (graphRegistry_set registry head)
  | graphStore head tail ih =>
    exact ih (maintainedStorage_graphStore storage head) (sourceGraphCellStore_otherRegistry storage.core.live registry head)
  | graphDelete head tail ih => exact ih (maintainedStorage_graphDelete storage head) (graphRegistry_otherDelete registry head)
  | childDelete head tail ih => exact ih (maintainedStorage_childDelete storage head) (graphRegistry_otherDelete registry head)
  | intervalDelete head tail ih => exact ih (maintainedStorage_intervalDelete storage head) (graphRegistry_otherDelete registry head)
  | otherWrite typed owned allowed head tail ih =>
    apply ih (maintainedStorage_otherWrite storage typed owned allowed head)
    apply graphRegistry_roleFrame registry (dictionaryWrite_roleFrame typed owned head)
    all_goals cases allowed <;> simp_all [graphDictionaryRole,graphSuccessorRole,ne_comm]
  | otherDelete typed owned allowed head tail ih =>
    exact ih (maintainedStorage_otherDelete storage typed owned allowed head) (graphRegistry_otherDelete registry head)

private theorem setup_registry {before after : OwnedHeap}
    {sources graph allsources stack visited dictionary : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    GraphCellRegistry after dictionary := by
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
    exact graphRegistry_allocate live4 graph4 initialVisited

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩

theorem sourceUfRebuild_predecessorRegistry {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph predecessor sources allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before predecessor)
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    GraphCellRegistry after predecessor := by
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have argumentsLive := allocateOwned_live live rootList
    have argumentsGraph := graphRegistry_allocate live registry rootList
    have argumentsPred := graphRegistry_allocate live predRegistry rootList
    have controlsLive := (sourceRebuildSetup_registry argumentsLive argumentsGraph setup).1
    have controlsPred := setup_registry argumentsLive argumentsPred setup
    have constructedPred := graphRegistry_privateFrame controlsPred (sourceBackendSeed_privateFrame controlsLive seed).2
    have seeded := sourceRebuildSetupSeed_maintained argumentsLive argumentsGraph setup seed
    have history := sourceRebuildWhile_history seeded loop
    have loopPred := maintainedHistory_otherGraphRegistry seeded constructedPred history
    have loopStorage := maintainedHistory_projection seeded history
    have returnedPred := graphRegistry_allocate loopStorage.core.live loopPred returnTuple
    exact assign_graph (assign_graph (assign_graph returnedPred treeWrite) intervalWrite) reverseWrite

end LNF.Reducible.DfsD3
