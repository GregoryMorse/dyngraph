module

public import LNF.Reducible.SourceDfsMaintainedHistory

public section

/-! Actual initializers and graph timing produce the maintained registry. No
    fixed graph node type/payload or current owner/live certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceInitClock_graphRegistry {before after : OwnedHeap} {graph cell intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceInitClockRun cell intervals reverse before after) : GraphCellRegistry after graph := by
  cases run with
  | create list interval rev =>
    exact graphRegistry_allocate (allocateOwned_live (allocateOwned_live live list) interval)
      (graphRegistry_allocate (allocateOwned_live live list) (graphRegistry_allocate live registry list) interval) rev

theorem sourceInitDfs_maintained {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat} (reads : NativeGraphInputReads heap graph)
    (run : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph := by
  obtain ⟨live, registry⟩ := nativeGraphInput_registry reads
  have core := sourceInitDfs_core live run
  cases run with
  | initializeRun tree clock =>
    obtain ⟨fields, treeLive, children, frame⟩ := sourceTreeConstructor_joint live tree
    exact ⟨core, sourceInitClock_graphRegistry treeLive (graphRegistry_privateFrame registry frame) clock⟩

theorem sourceInitDfs_newGraph {heap : Heap} {constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse (unownedHeap heap) constructed)
    (allocate : allocateOwned constructed graph graphDictionaryRole (.dictionary (fun _ => none) []) = some after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph := by
  have core := sourceInitDfs_noStorageCertificate run
  exact ⟨backendCore_allocate core allocate, graphRegistry_empty allocate⟩

theorem sourceEmptyBackendSeed_maintained {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph intervals reverse : Nat} {root : Int} {check depth : Bool}
    (reads : NativeGraphInputReads heap graph)
    (run : SourceBackendSeedRun layout root check depth intervals reverse (taggedNativeGraph heap graph) after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph := by
  obtain ⟨live, registry⟩ := nativeGraphInput_registry reads
  have core := sourceEmptyBackendSeed_core live run
  cases run with
  | seed tree clock =>
    obtain ⟨fields, treeLive, children, frame⟩ := sourceTreeConstructor_joint live tree
    have treeRegistry := graphRegistry_privateFrame registry frame
    cases clock with
    | dictionaries interval rev =>
      exact ⟨core, graphRegistry_allocate (allocateOwned_live treeLive interval)
        (graphRegistry_allocate treeLive treeRegistry interval) rev⟩

theorem sourceInitDfs_dictionaryTypes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse before after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  cases run with
  | initializeRun tree clock =>
    have reverseType := (sourceInitClock_payloads clock).2.2
    have parent := (sourceTreeConstructor_payloads tree).2.2.1
    exact ⟨⟨_, _, (sourceInitClock_existingFrame clock _ _ parent).trans parent⟩, ⟨_, _, reverseType⟩⟩

theorem sourceInitDfs_maintainedHistory {heap : Heap} {constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat}
    (reads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : MaintainedBackendHistory layout.tree layout.successors intervals reverse graph constructed after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph :=
  maintainedHistory_projection (sourceInitDfs_maintained reads seed) history

theorem sourceInitDfs_historyAttributes {initial constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat}
    (seed : SourceInitDfsRun layout cell intervals reverse initial constructed)
    (history : MaintainedBackendHistory layout.tree layout.successors intervals reverse graph constructed after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) order) := by
  obtain ⟨order, typed⟩ := sourceInitDfs_attributes seed
  exact ⟨order, (maintainedHistory_attributeFrame typed history).trans typed⟩

theorem sourceInitDfs_historyDictionaryTypes {initial constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat}
    (seed : SourceInitDfsRun layout cell intervals reverse initial constructed)
    (history : MaintainedBackendHistory layout.tree layout.successors intervals reverse graph constructed after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  obtain ⟨parent, rev⟩ := sourceInitDfs_dictionaryTypes seed
  exact ⟨maintainedHistory_dictionaryType parent history, maintainedHistory_dictionaryType rev history⟩

end LNF.Reducible.DfsD3
