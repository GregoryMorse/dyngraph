module

public import LNF.Reducible.SourceRebuildChildFreshHistory
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Actual setup, constructor and native rebuild derive reachable child-cell
    freshness relative to their input heap. No AFTER domain is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildSetup_occupancyExtension {baseline : Heap} {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    exact sourceHeapOccupancyExtension_allocate
      (sourceHeapOccupancyExtension_allocate
        (sourceHeapOccupancyExtension_allocate
          (sourceHeapOccupancyExtension_allocate
            (sourceHeapOccupancyExtension_allocate extension filterList) concatenate) initialTuple) initialStack) initialVisited

theorem sourceTreeOptionalLevel_occupancyExtension {baseline : Heap} {before after : OwnedHeap}
    {tree levels : Nat} {root : Int} {depth : Bool}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : TreeOptionalLevelRun tree levels root depth before after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  cases run with
  | disabled => exact extension
  | enabled allocate assign =>
    exact sourceHeapOccupancyExtension_attribute (sourceHeapOccupancyExtension_allocate extension allocate) assign

theorem sourceTreeConstructor_occupancyExtension {baseline : Heap} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  cases run with
  | @create self rootedState childrenState parented succeeded predicatedState leveledState checked flagged listed afterState allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have rooted := sourceHeapOccupancyExtension_attribute
      (sourceHeapOccupancyExtension_allocate extension allocateSelf) virtualRoot
    have children : SourceHeapOccupancyExtension baseline childrenState.heap := by
      cases childRhs with
      | create list dict =>
        exact sourceHeapOccupancyExtension_allocate (sourceHeapOccupancyExtension_allocate rooted list) dict
    have predicated := sourceHeapOccupancyExtension_attribute
      (sourceHeapOccupancyExtension_attribute (sourceHeapOccupancyExtension_allocate children parentRhs) successorField) parentField
    have leveled := sourceTreeOptionalLevel_occupancyExtension predicated level
    exact sourceHeapOccupancyExtension_attribute
      (sourceHeapOccupancyExtension_allocate
        (sourceHeapOccupancyExtension_attribute (sourceHeapOccupancyExtension_attribute leveled checkField) depthField) rootList) rootField

theorem sourceBackendSeed_occupancyExtension {baseline : Heap} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  cases run with
  | seed tree clock =>
    have constructed := sourceTreeConstructor_occupancyExtension extension tree
    cases clock with
    | dictionaries interval rev =>
      exact sourceHeapOccupancyExtension_allocate (sourceHeapOccupancyExtension_allocate constructed interval) rev

private theorem freshDomain_allocate {baseline : Heap} {before after : OwnedHeap}
    {children address : Nat} {role : StorageRole} {object : Object}
    (typed : ∃ entries order, before.heap children = some (.dictionary entries order))
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : allocateOwned before address role object = some after) :
    SourceRebuildChildCellFreshDomain baseline after.heap children := by
  obtain ⟨entries,order,typed⟩ := typed
  have frame := allocateOwned_existingObjects run children (.dictionary entries order) typed
  intro node cell read
  exact domain node cell (by simpa only [readSubscript,frame] using read)

theorem sourceBackendSeed_childCellFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildChildCellFreshDomain baseline after.heap layout.successors := by
  cases run with
  | seed tree clock =>
    have constructed := sourceTreeConstructor_childCellFreshDomain extension tree
    have typed := (sourceTreeConstructor_payloads tree).2.1
    cases clock with
    | dictionaries interval rev =>
      have intervalTyped := (allocateOwned_existingObjects interval _ _ typed).trans typed
      exact freshDomain_allocate ⟨_,_,intervalTyped⟩
        (freshDomain_allocate ⟨_,_,typed⟩ constructed interval) rev

theorem sourceWholeRebuild_reachableChildCellsFresh {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    SourceHeapOccupancyExtension before.heap after.heap ∧
      SourceRebuildChildCellFreshDomain before.heap after.heap layout.successors := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have controls := sourceRebuildSetup_occupancyExtension (sourceHeapOccupancyExtension_refl _) setup
    have constructed := sourceBackendSeed_occupancyExtension controls seed
    have fresh := sourceBackendSeed_childCellFreshDomain controls seed
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history storage loop
    obtain ⟨loopExtension,loopFresh⟩ := maintainedHistory_childCellFreshDomain storage constructed fresh history
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨address,entries,keys,reference,typed,owned⟩ := current.core.children.dictionary
    have same : address = layout.successors := Value.reference.inj reference.symm
    subst address
    exact ⟨sourceHeapOccupancyExtension_allocate loopExtension returnTuple,
      freshDomain_allocate ⟨entries,keys,typed⟩ loopFresh returnTuple⟩

end LNF.Reducible.DfsD3
