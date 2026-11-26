module

public import LNF.Reducible.SourceWholeRebuildEntryOrder
import LNF.Reducible.SourceCallerAcyclicHierarchy
import LNF.Reducible.SourceCallerConstructedIntervalValid

public section

/-! Actual caller parent and entry rows decode the exact paper parent_strict
clause. The same decoded parent spans from the virtual root. Other Jungle
clauses and arbitrary legal-history propagation remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem sourceWholeRebuild_hierarchyParentAddress {N : Type u}
    {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {childLayout : ChildLayout N} {parents : Nat} {root : N} {tree : HybridTree N}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after)
    (treeSame : childLayout.tree = layout.tree)
    (hierarchy : GraphHierarchy after childLayout parents root tree) : parents = layout.parents := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have history := sourceRebuildWhile_history storage loop
    obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seed
    have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
    have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
    have field : readAttribute after.heap (.reference layout.tree) "pred" = some (.reference layout.parents) := by
      simp [readAttribute,finalAttributes,constructorAttributes,attributePut]
    have actual := hierarchy.hierarchy.parentField
    rw [treeSame] at actual
    exact Value.reference.inj (Option.some.inj (actual.symm.trans field))

theorem graphHierarchy_clockParentStrict {N : Type u}
    {after : OwnedHeap} {childLayout : ChildLayout N} {parents : Nat} {root : N}
    {tree : HybridTree N} {clockLayout : ClockLayout N} {clock : HybridClock N}
    (hierarchy : GraphHierarchy after childLayout parents root tree)
    (memory : ClockEventMemory after clockLayout clock)
    (sameLabels : childLayout.label = clockLayout.label)
    (ordering : SourceParentEntryOrder after.heap parents clockLayout.intervals) :
    ∀ target source, tree.parent target = some source → clock.pre source < clock.pre target := by
  intro target source parent
  have read : readSubscript after.heap (.reference parents) (.integer (clockLayout.label target)) =
      some (.integer (clockLayout.label source)) := by
    simpa only [sameLabels,parent,sourceNodeValue] using hierarchy.hierarchy.parentReads target
  have entry : ∀ node, SourceIntervalEntryAt after.heap clockLayout.intervals
      (clockLayout.label node) (clock.pre node : Int) := by
    intro node
    exact ⟨clockLayout.cell node,.integer (clock.post node),memory.cellRead node,memory.cells node⟩
  have strict := ordering _ _ _ _ read (entry target) (entry source)
  omega

theorem sourceRedSeqRegistration_constructedParentStrict {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ childLayout : ChildLayout (Option V), ∃ parents : Nat, ∃ tree : HybridTree (Option V),
    ∃ clockLayout : ClockLayout (Option V), ∃ clock : HybridClock (Option V), ∃ parent : V → Option V,
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧ parents = treeLayout.parents ∧
      GraphHierarchy after childLayout parents none tree ∧
      (∀ node, tree.parent node = none ↔ node = none) ∧
      (∀ target source, tree.parent target = some source ↔ target ∈ tree.children source) ∧
      clockLayout.label = label ∧ clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      ClockEventMemory after clockLayout clock ∧
      SourceWholeRebuildClockTrace sourced after treeLayout sources layout.successors allsources stack visited intervals reverse (clock.time : Int) ∧
      1 ≤ clock.time ∧ (∀ node, clock.pre node < clock.time ∧ clock.post node < clock.time) ∧
      (∀ node, after.owners (clockLayout.cell node) = some (.intervalList (label node))) ∧
      (∀ node, clock.pre node < clock.post node) ∧
      (∀ node, tree.parent (some node) = some (parent node)) ∧
      (∀ node, Reach (LNF.parentEdge parent) none (some node)) ∧
      (∀ node, clock.pre (parent node) < clock.pre (some node)) := by
  obtain ⟨childLayout,parents,tree,childLabel,treeSame,dictionarySame,hierarchy,nilOnlyRoot,incidence,
    rank,noBack,rooted,parent,parentReads,spans⟩ :=
    sourceRedSeqRegistration_constructedAcyclicHierarchy live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨clockLayout,clock,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,valid⟩ :=
    sourceRedSeqRegistration_constructedIntervalValid live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have parentAddress := sourceWholeRebuild_hierarchyParentAddress sourcedLive sourcedRegistry run treeSame hierarchy
  have ordering := sourceWholeRebuild_parentEntryOrder sourcedLive sourcedRegistry run
  have decoded := graphHierarchy_clockParentStrict hierarchy memory (childLabel.trans clockLabel.symm)
    (by simpa only [parentAddress,intervalSame] using ordering)
  exact ⟨childLayout,parents,tree,clockLayout,clock,parent,childLabel,treeSame,dictionarySame,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,memory,trace,positive,bounds,owners,
    valid,parentReads,spans,fun node => decoded (some node) (parent node) (parentReads node)⟩

end LNF.Reducible.DfsD3
