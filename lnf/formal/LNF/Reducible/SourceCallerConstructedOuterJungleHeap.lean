module

public import LNF.Reducible.SourceCallerConstructedGraphMemory
import LNF.Reducible.SourceCallerConstructedAncestry
import LNF.Reducible.SourceDfsOuterMemory

public section

/-! One actual caller certificate shares its native hierarchy, clock and all Jungle laws. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedOuterJungleHeap {V : Type u}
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
    ∃ outer : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ successors : Option V → List (Option V), ∃ jungle : LNF.Jungle V,
      outer.children.label = label ∧ outer.children.tree = treeLayout.tree ∧
      outer.children.dictionary = treeLayout.successors ∧ outer.graph = layout.successors ∧
      outer.intervals = intervals ∧ outer.reverse = reverse ∧
      StorageLive after ∧ GraphHierarchy after outer.children outer.parent none tree ∧
      ClockEventMemory after (loopClockLayout outer) clock ∧
      GraphSourceMemory after (loopGraphLayout outer) none successors ∧
      readAttribute after.heap (.reference outer.children.tree) "virtual_root" = some (.integer (outer.children.label none)) ∧
      (∀ node, tree.parent node = none ↔ node = none) ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      tree.parent = jungleSourceParent jungle ∧ clock.pre = jungle.pre ∧ clock.post = jungle.post := by
  obtain ⟨children,parents,tree,clockLayout,clock,parent,childLabel,treeSame,childDictionary,parentAddress,
    hierarchy,nilOnlyRoot,incidence,clockLabel,intervalSame,reverseSame,events,trace,positive,bounds,owners,
    valid,parentReads,spans,parentStrict,preUnique,postUnique,eventsDistinct,laminar,postStrict,ancestry⟩ :=
    sourceRedSeqRegistration_constructedAncestry live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  let jungle : LNF.Jungle V :=
    { parent := parent, pre := clock.pre, post := clock.post,
      interval_valid := valid, pre_injective := preUnique, post_injective := postUnique,
      interval_laminar := laminar, events_distinct := eventsDistinct, parent_strict := parentStrict,
      spans := spans, ancestry_intervals := ancestry }
  have parentSame : tree.parent = jungleSourceParent jungle := by
    funext node
    cases node with
    | none => exact hierarchy.rootNil
    | some node => exact parentReads node
  obtain ⟨graph,successors,graphLabel,graphAddress,afterLive,graphMemory,members⟩ :=
    sourceRedSeqRegistration_constructedGraphSourceMemory live rootLabel virtualLabel injective covered
      init registration seed sourceArgument run
  let outer : SourceLoopLayout (Option V) :=
    ⟨children,parents,clockLayout.intervals,clockLayout.reverse,clockLayout.cell,0,graph.dictionary,graph.cell,stack,visited⟩
  have clockSame : loopClockLayout outer = clockLayout := by
    cases clockLayout
    simp only [loopClockLayout,outer,ClockLayout.mk.injEq]
    exact ⟨childLabel.trans clockLabel.symm,True.intro,True.intro,True.intro⟩
  have graphSame : loopGraphLayout outer = graph := by
    cases graph
    simp only [loopGraphLayout,outer,GraphSourceLayout.mk.injEq]
    exact ⟨childLabel.trans graphLabel.symm,True.intro,True.intro⟩
  have actualRoot : readAttribute after.heap (.reference children.tree) "virtual_root" = some (.integer (children.label none)) := by
    obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
      sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
    cases run with
    | rebuild setup seedRun loop returnTuple =>
      have initial := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seedRun
      have history := sourceRebuildWhile_history initial loop
      obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seedRun
      have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
      have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
      simp [readAttribute,treeSame,childLabel,virtualLabel,finalAttributes,constructorAttributes,attributePut]
  refine ⟨outer,tree,clock,successors,jungle,childLabel,treeSame,childDictionary,graphAddress,intervalSame,reverseSame,
    afterLive,hierarchy,?_,?_,actualRoot,nilOnlyRoot,members,parentSame,rfl,rfl⟩
  · simpa only [clockSame] using events
  · simpa only [graphSame] using graphMemory

end LNF.Reducible.DfsD3
