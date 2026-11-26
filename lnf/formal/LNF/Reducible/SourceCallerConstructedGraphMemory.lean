module

import LNF.Reducible.SourceCallerWholeRebuildGraph
public import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Graph ownership on the actual caller heap, without retagging or AFTER premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedGraphSourceMemory {V : Type u}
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
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      StorageLive after ∧ GraphSourceMemory after graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) := by
  have coveredLabels : ∀ node : V, label (some node) ∈ nodes.map (fun node => label (some node)) ∨ label (some node) = 1 := by
    intro node
    rcases covered node with member | same
    · exact Or.inl (List.mem_map.mpr ⟨node,member,rfl⟩)
    · exact Or.inr (by simpa only [same] using rootLabel)
  obtain ⟨graph,successors,labelSame,address,_,reads,members⟩ :=
    sourceRedSeqRegistration_wholeRebuildGraphReads live init registration label injective coveredLabels
      seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have registry : GraphCellRegistry after graph.dictionary := by
    simpa only [address] using storage.graph
  exact ⟨graph,successors,labelSame,address,storage.core.live,graphRegistry_currentMemory registry reads,members⟩

end LNF.Reducible.DfsD3
