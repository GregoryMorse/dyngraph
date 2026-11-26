module

public import LNF.Reducible.SourceRebuildVisitedTreeRows
import LNF.Reducible.SourceWholeRebuildPendingStack
import LNF.Reducible.SourceWholeRebuildIntervalDomain
import LNF.Reducible.SourceCallerRebuildRealCoverage

public section

/-! Actual empty visited set and virtual-root pending tuple initialize the
real row invariant. Actual fixed-vertex caller coverage supplies every label. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceWholeRebuild_visitedTreeRowDomain {before after : OwnedHeap}
    {treeLayout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun treeLayout sources graph allsources stack visited intervals reverse none before after) :
    SourceRebuildVisitedTreeRowDomain after.heap treeLayout.tree treeLayout.successors visited := by
  cases run with
  | @rebuild controls constructed looped finalState finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
    have visitedDomain : SourceRebuildVisitedTreeRowDomain constructed.heap treeLayout.tree treeLayout.successors visited := by
      intro candidate real member
      simp [nativeIntSetContains,empty] at member
    have pendingDomain : SourceRebuildPendingTreeRowDomain constructed.heap treeLayout.tree treeLayout.successors [(tuple,0,.none)] := by
      intro row member real
      have same : row = (tuple,0,.none) := by simpa only [List.mem_singleton] using member
      subst row
      exact False.elim (real rfl)
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have childField : readAttribute constructed.heap (.reference treeLayout.tree) "succ" = some (.reference treeLayout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have domains := sourceRebuildWhile_visitedTreeRowDomain storage empty visitedDomain pending pendingDomain childField loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨values,visitedTyped,monotone⟩ := sourceRebuildWhile_visitedMonotone empty loop
    have visitedFrame := allocateOwned_existingObjects returnTuple _ _ visitedTyped
    intro candidate real member
    have prior : nativeIntSetContains looped.heap (.reference visited) candidate = some true := by
      simpa only [nativeIntSetContains,visitedFrame] using member
    exact sourceRebuildTreeRowDomain_treeFrame current (domains candidate real prior)
      (ownedTreeFrame_allocation current.core.live returnTuple)

theorem sourceRedSeqRegistration_wholeRebuildTreeRows {V : Type u}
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
    ∀ node : V, SourceRebuildTreeRowDomain after.heap treeLayout.tree treeLayout.successors (label (some node)) := by
  have coverage := sourceRedSeqRegistration_wholeRebuildRealCoverage live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have domains := sourceWholeRebuild_visitedTreeRowDomain sourcedLive sourcedRegistry run
  intro node
  have real : label (some node) ≠ 0 := by
    intro equal
    have impossible := injective (equal.trans virtualLabel.symm)
    cases impossible
  exact domains (label (some node)) real (coverage node)

end LNF.Reducible.DfsD3
