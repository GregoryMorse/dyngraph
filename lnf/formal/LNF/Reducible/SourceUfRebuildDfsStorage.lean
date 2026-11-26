module

public import LNF.Reducible.SourceUfRebuildDfsResult

public section

/-! Native storage survives the actual UF caller DFS-result assignments.
    Caller private ownership separates it from tree attributes; native type
    separation protects graph dictionaries/sets without token exclusions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_roleFrame {before after : OwnedHeap} {self token : Nat}
    {name : String} {value : Value}
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    RoleHeapFrame before.owners before.heap after.heap (.privateStorage token) := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap self <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rw [← actual]
  exact replaceOwned_roleFrame _ owned

private theorem assign_core {before after : OwnedHeap}
    {self token tree children intervals reverse : Nat} {name : String} {value : Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    BackendStorageCore after tree children intervals reverse := by
  have frame := assign_roleFrame owned run
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨clock⟩ := core.clock
  have result : BackendStorageCore ⟨after.heap,before.owners⟩ tree children intervals reverse :=
    ⟨by simpa only [StorageLive,owners] using ownedTreeAttributeAssign_live core.live run,
      treeFieldRegistry_heapFrame core.fields (frame tree .treeAttributes core.fields.owned (by simp)),
      childRegistry_afterRole core.children frame (by simp) (by intro node; simp),
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩
  simpa only [← owners] using result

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

private theorem assign_storage {before after : OwnedHeap}
    {self token tree children intervals reverse graph : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  ⟨assign_core storage.core owned run,assign_graph storage.graph run⟩

theorem sourceUfRebuild_dfsStorage {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse token : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph ∧
    after.owners self = some (.privateStorage token) := by
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have argumentsLive := allocateOwned_live live rootList
    have argumentsOwned := (allocateOwned_old_frame live owned rootList).2.trans owned
    have argumentsGraph := graphRegistry_allocate live registry rootList
    have seeded := sourceRebuildSetupSeed_maintained argumentsLive argumentsGraph setup seed
    have history := sourceRebuildWhile_history seeded loop
    have returnedStorage := maintainedStorage_allocate (maintainedHistory_projection seeded history) returnTuple
    obtain ⟨attrs,attrOrder,typed⟩ := ufReadAttribute_beforeType rootRead
    have allocationFrame := allocateOwned_old_frame live owned rootList
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have returnedOwned := (sourceWholeRebuild_observerAttributeFrame argumentsLive argumentsGraph
      (allocationFrame.1.trans typed) argumentsOwned dfs).2.trans argumentsOwned
    have first := assign_storage returnedStorage returnedOwned treeWrite
    have firstOwned : _ := returnedOwned
    rw [← ownedTreeAttributeAssign_owners treeWrite] at firstOwned
    have second := assign_storage first firstOwned intervalWrite
    have secondOwned : _ := firstOwned
    rw [← ownedTreeAttributeAssign_owners intervalWrite] at secondOwned
    exact ⟨assign_storage second secondOwned reverseWrite,
      by simpa only [ownedTreeAttributeAssign_owners reverseWrite] using secondOwned⟩

end LNF.Reducible.DfsD3
