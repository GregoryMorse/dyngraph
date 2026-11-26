module

public import LNF.Reducible.SourceDfsRebuildSetup

public section

/-! Whole finite normal source rebuild: setup, literal default root-zero seed,
    while control from t=1, and fresh return tuple. Storage/attributes/types
    are outputs, not accepted current/after configuration certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceWholeRebuildRun (layout : TreeConstructorLayout) (sources graph allsources stack visited intervals reverse : Nat)
    (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | rebuild {controls constructed looped after : OwnedHeap} {finalTime : Int} {returnedTuple : Nat}
      (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
      (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
      (loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited order
        1 constructed finalTime looped)
      (returnTuple : allocateOwned looped returnedTuple (.privateStorage 14)
        (.array [.reference layout.tree, .reference intervals, .reference reverse]) = some after) :
      SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after

theorem sourceWholeRebuild_maintained {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (reads : NativeGraphInputReads heap graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order
      (taggedNativeGraph heap graph) after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph := by
  obtain ⟨live, registry⟩ := nativeGraphInput_registry reads
  cases run with
  | rebuild setup seed loop returnTuple =>
    have constructed := sourceRebuildSetupSeed_maintained live registry setup seed
    exact maintainedStorage_allocate (sourceRebuildWhile_maintained constructed loop) returnTuple

theorem sourceWholeRebuild_attributes {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (reads : NativeGraphInputReads heap graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order
      (taggedNativeGraph heap graph) after) :
    ∃ attributeOrder, after.heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) attributeOrder) := by
  obtain ⟨live, registry⟩ := nativeGraphInput_registry reads
  cases run with
  | rebuild setup seed loop returnTuple =>
    have constructed := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history constructed loop
    obtain ⟨attributeOrder, typed⟩ := sourceBackendSeed_attributes seed
    have looped := (maintainedHistory_attributeFrame typed history).trans typed
    exact ⟨attributeOrder, (allocateOwned_existingObjects returnTuple _ _ looped).trans looped⟩

theorem sourceWholeRebuild_dictionaryTypes {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (reads : NativeGraphInputReads heap graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order
      (taggedNativeGraph heap graph) after) :
    (∃ entries keyOrder, after.heap layout.parents = some (.dictionary entries keyOrder)) ∧
    (∃ entries keyOrder, after.heap reverse = some (.dictionary entries keyOrder)) := by
  obtain ⟨live, registry⟩ := nativeGraphInput_registry reads
  cases run with
  | rebuild setup seed loop returnTuple =>
    have constructed := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history constructed loop
    have types := sourceBackendSeed_dictionaryTypes seed
    exact ⟨dictionaryType_allocate (maintainedHistory_dictionaryType types.1 history) returnTuple,
      dictionaryType_allocate (maintainedHistory_dictionaryType types.2 history) returnTuple⟩

end LNF.Reducible.DfsD3
