module

public import LNF.Reducible.SourceCallerConstructedD3JungleGuards
import LNF.Reducible.SourceDfsDeletionEffects
import LNF.Reducible.SourceCallerCompleteGraphHistory
import LNF.Reducible.SourceCallerRebuildContinuation
import LNF.Reducible.SourceRebuildFirstRootPop

public section

/-! The offline rebuilt return tuple is fresh and cannot be the existing
caller DFS tuple. This does not identify its computed Jungle with the live
incremental caller Jungle, or assert preservation of mutable tuple contents. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem setupPrivateFrame {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    PrivateStorageFrame before after := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have l1 := allocateOwned_live live filterList
    have l2 := allocateOwned_live l1 concatenate
    have l3 := allocateOwned_live l2 initialTuple
    have l4 := allocateOwned_live l3 initialStack
    exact privateStorageFrame_trans (privateStorageFrame_allocation live filterList)
      (privateStorageFrame_trans (privateStorageFrame_allocation l1 concatenate)
        (privateStorageFrame_trans (privateStorageFrame_allocation l2 initialTuple)
          (privateStorageFrame_trans (privateStorageFrame_allocation l3 initialStack)
            (privateStorageFrame_allocation l4 initialVisited))))

theorem sourceWholeRebuild_oldPrivateOwners {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    ∀ address token, before.owners address = some (.privateStorage token) →
      after.owners address = some (.privateStorage token) := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have controls := sourceRebuildSetup_registry live registry setup
    have setupFrame := setupPrivateFrame live setup
    have seedFrame := sourceBackendSeed_privateFrame controls.1 seed
    have constructed := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history constructed loop
    have looped := maintainedHistory_projection constructed history
    intro address token owned
    have controlOwner := (setupFrame address token owned).2.trans owned
    have constructedOwner := (seedFrame.2 address token controlOwner).2.trans controlOwner
    have loopOwner := maintainedHistory_oldOwners constructed history address _ constructedOwner
    exact (allocateOwned_old_frame looped.core.live loopOwner returnTuple).2.trans loopOwner

theorem sourceWholeRebuild_callerReturnTupleSeparation {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse callerTuple : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners callerTuple = some (.privateStorage 34))
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    after.owners callerTuple = some (.privateStorage 34) ∧
      ∃ returnedTuple, after.owners returnedTuple = some (.privateStorage 14) ∧
        sourceCallerDfsOperands after.heap returnedTuple = some (layout.tree,intervals,reverse) ∧
        returnedTuple ≠ callerTuple := by
  have old := sourceWholeRebuild_oldPrivateOwners live registry run callerTuple 34 callerOwned
  obtain ⟨returnedTuple,owned,operands⟩ := sourceWholeRebuild_returnOperands run
  refine ⟨old,returnedTuple,owned,operands,?_⟩
  intro same
  subst returnedTuple
  rw [old] at owned
  cases owned

universe u
theorem sourceRedSeqRegistration_rebuildTupleSeparation {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List Int} {edges : List (V × V)} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive origin)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse order sourced after) :
    after.owners layout.dfsTuple = some (.privateStorage 34) ∧
      ∃ returnedTuple, after.owners returnedTuple = some (.privateStorage 14) ∧
        sourceCallerDfsOperands after.heap returnedTuple = some (treeLayout.tree,intervals,reverse) ∧
        returnedTuple ≠ layout.dfsTuple := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registeredMemory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have registeredDomain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  have seededMemory := (sourceCallerSeedEdges_memoryDomain registeredMemory registeredDomain seed).1
  have tupleOwner := (allocateOwned_old_frame seededMemory.storage.core.live
    seededMemory.dfsTuple.owned sourceArgument).2.trans seededMemory.dfsTuple.owned
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  exact sourceWholeRebuild_callerReturnTupleSeparation sourcedLive sourcedRegistry tupleOwner run

theorem sourceRedSeqStateRun_completeCalls_rebuildTupleSeparation
    {origin initialized current sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {sources allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive origin)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized current)
    (sourceArgument : allocateOwned current sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse order sourced after) :
    sourceCallerDfsOperands sourced.heap layout.dfsTuple =
        some (layout.dfs.tree,layout.intervals,layout.reverse) ∧
      after.owners layout.dfsTuple = some (.privateStorage 34) ∧
      ∃ returnedTuple, after.owners returnedTuple = some (.privateStorage 14) ∧
        sourceCallerDfsOperands after.heap returnedTuple = some (treeLayout.tree,intervals,reverse) ∧
        returnedTuple ≠ layout.dfsTuple := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have memory := (sourceRedSeqCompleteCallsHistory_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) calls).1
  have oldFrame := allocateOwned_old_frame memory.storage.core.live memory.dfsTuple.owned sourceArgument
  have sourcedTuple : SourceCallerDfsTupleMemory sourced layout.dfsTuple
      layout.dfs.tree layout.intervals layout.reverse :=
    ⟨oldFrame.2.trans memory.dfsTuple.owned,oldFrame.1.trans memory.dfsTuple.typed⟩
  have sourcedLive := allocateOwned_live memory.storage.core.live sourceArgument
  have registry := graphRegistry_allocate memory.storage.core.live memory.storage.successors sourceArgument
  exact ⟨sourceCallerDfsTupleMemory_operands sourcedTuple,
    sourceWholeRebuild_callerReturnTupleSeparation sourcedLive registry sourcedTuple.owned run⟩

end LNF.Reducible.DfsD3
