module

public import LNF.Reducible.SourceWholeRebuildGraph

public section

/-! Bind the native rebuild to graph cells derived from actual registration
    and chronological paired seed edges, without an AFTER graph premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_sourcedGraphInputReads {V : Type u}
    {origin initialized registered seeded sourced : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int} {edges : List (V × V)} {sources : Nat}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced) :
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads sourced.heap graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) := by
  obtain ⟨graph,successors,labelSame,address,reads,members,memory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  exact ⟨graph,successors,labelSame,address,
    graphInputReads_existingObjects reads (allocateOwned_existingObjects sourceArgument),members⟩

theorem sourceRedSeqRegistration_wholeRebuildGraphReads {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {rebuildLayout : TreeConstructorLayout}
    {nodes : List Int} {edges : List (V × V)}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun rebuildLayout sources layout.successors allsources stack visited intervals reverse none
      sourced after) :
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads sourced.heap graph none successors ∧
      GraphInputReads after.heap graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) := by
  obtain ⟨graph,successors,labelSame,address,reads,members⟩ :=
    sourceRedSeqRegistration_sourcedGraphInputReads live init registration label injective covered seed sourceArgument
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,entries,keys,dictionaryTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have graphRegistry : GraphCellRegistry sourced graph.dictionary := by
    rw [address]; exact sourcedRegistry
  have actual : SourceWholeRebuildRun rebuildLayout sources graph.dictionary allsources stack visited intervals reverse none
      sourced after := by
    simpa only [address] using run
  exact ⟨graph,successors,labelSame,address,reads,
    sourceWholeRebuild_semanticGraphReads sourcedLive graphRegistry reads actual,members⟩

end LNF.Reducible.DfsD3
