module

public import LNF.Reducible.SourceRebuildSetupContinuation
import LNF.Reducible.SourceCallerSeedKeyOrder

public section

/-! Actual root1 constructor/registration/seed/source argument supplies the
    ordinary native input domain for the first-root continuation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

universe u
theorem sourceRedSeqRegistration_rebuildInputDomain {V : Type u}
    {origin initialized registered seeded sourced : OwnedHeap}
    {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {label : Option V → Int}
    {sources : Nat}
    (live : StorageLive origin)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced) :
    StorageLive sourced ∧ GraphCellRegistry sourced layout.successors ∧
      sourced.heap sources = some (.array [.integer 1]) ∧
      ∃ entries keys, sourced.heap layout.successors = some (.dictionary entries keys) := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have memory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  have seededMemory := (sourceCallerSeedEdges_memoryDomain memory domain seed).1
  have sourcedLive := allocateOwned_live seededMemory.storage.core.live sourceArgument
  obtain ⟨entries,keys,typed,order,coverage⟩ := sourceRedSeqStateRegistration_seedKeyOrder live init registration seed
  have sourceTyped := (allocateOwned_new_role sourceArgument).2
  have dictionaryTyped := (allocateOwned_existingObjects sourceArgument _ _ typed).trans typed
  have sourcedRegistry := graphRegistry_allocate seededMemory.storage.core.live seededMemory.storage.successors sourceArgument
  exact ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩

theorem sourceRedSeqRegistration_rebuildFirstRootContinuation {V : Type u}
    {origin initialized registered seeded sourced controls constructed after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {rebuildLayout : TreeConstructorLayout}
    {nodes : List Int} {edges : List (V × V)} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat} {finalTime : Int}
    (live : StorageLive origin)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (setup : SourceRebuildSetupRun sources layout.successors allsources stack visited sourced controls)
    (backendSeed : SourceBackendSeedRun rebuildLayout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
      allsources stack visited none 1 constructed finalTime after) :
    ∃ (iterated : OwnedHeap) (address : Nat) (popped : Heap)
      (prepared nextIterated : OwnedHeap) (childCursor : Value) (parentTuple : Nat) (nextTime : Int),
      readSubscript iterated.heap (.reference rebuildLayout.parents) (.integer 1) = some (.integer 0) ∧
      popped parentTuple = some (.array [.integer 0,.reference address]) ∧
      popped stack = some (.array [.reference parentTuple]) ∧
      SourceRebuildPrepareRun intervals reverse layout.successors allsources visited none 1 2 .none
        ⟨popped,iterated.owners⟩ childCursor 3 prepared ∧
      SourceRebuildScanRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors stack visited none
        1 3 childCursor 0 prepared nextTime nextIterated ∧
      SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors allsources stack visited none
        nextTime nextIterated finalTime after := by
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  exact sourceRebuildSetupSeed_whileFirstRootContinuation sourcedLive sourcedRegistry sourceTyped dictionaryTyped
    setup backendSeed loop

end LNF.Reducible.DfsD3
