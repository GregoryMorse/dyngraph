module

public import LNF.Reducible.SourceRebuildVisitedIntervalDomain
import LNF.Reducible.SourceCallerRebuildContinuation
import LNF.Reducible.SourceCallerRebuildRealCoverage
public import LNF.Reducible.SourceCallerSeedEdges
import LNF.Reducible.SourceRebuildFirstRootDescent
import LNF.Reducible.SourceRebuildVisitedEvolution

public section

/-! Initialization supplies the empty visited domain. Compose the actual whole
rebuild and actual fixed-vertex caller visitation without AFTER premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceWholeRebuild_visitedIntervalReferences {before after : OwnedHeap}
    {treeLayout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun treeLayout sources graph allsources stack visited intervals reverse order before after) :
    ∀ node, nativeIntSetContains after.heap (.reference visited) node = some true → ∃ cell,
      readSubscript after.heap (.reference intervals) (.integer node) = some (.reference cell) ∧
      after.owners cell = some (.intervalList node) := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
    have domain : SourceRebuildVisitedIntervalDomain constructed.heap intervals visited := by
      intro node member
      simp [nativeIntSetContains,empty] at member
    have references := sourceRebuildWhile_visitedIntervalReferences storage empty domain loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨values,visitedTyped,monotone⟩ := sourceRebuildWhile_visitedMonotone empty loop
    have visitedFrame := allocateOwned_existingObjects returnTuple _ _ visitedTyped
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have intervalFrame := allocateOwned_existingObjects returnTuple _ _ typed
    intro node visitedNode
    have member : nativeIntSetContains looped.heap (.reference visited) node = some true := by
      simpa only [nativeIntSetContains,visitedFrame] using visitedNode
    obtain ⟨cell,read,owned⟩ := references node member
    have ownerFrame := (allocateOwned_old_frame current.core.live owned returnTuple).2
    exact ⟨cell,by simpa only [readSubscript,intervalFrame] using read,ownerFrame.trans owned⟩

theorem sourceRedSeqRegistration_wholeRebuildIntervalReferences {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {stateLayout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {root : V} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun stateLayout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop stateLayout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label stateLayout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none sourced after) :
    ∀ node : V, ∃ cell,
      readSubscript after.heap (.reference intervals) (.integer (label (some node))) = some (.reference cell) ∧
      after.owners cell = some (.intervalList (label (some node))) := by
  have coverage := sourceRedSeqRegistration_wholeRebuildRealCoverage live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have references := sourceWholeRebuild_visitedIntervalReferences sourcedLive sourcedRegistry run
  intro node
  exact references (label (some node)) (coverage node)

end LNF.Reducible.DfsD3
