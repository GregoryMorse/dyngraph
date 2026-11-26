module

public import LNF.Reducible.SourceCallerRebuildDecodedParents
import LNF.Reducible.SourceCallerRebuildDecodedChildren
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! A shared label convention binds the actual caller graph and the decoded
    native child/parent/interval address layouts. This does not assert Jungle
    consistency, timestamp order, reverse-clock semantics or a virtual Tree row. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_wholeRebuildDecodedRowLayout {V : Type u}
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
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
    ∃ childLayout : ChildLayout V, ∃ clockLayout : ClockLayout V,
    ∃ parents : Nat, ∃ children : V → List V, ∃ semanticParents : V → Option V,
    ∃ pre post : V → Int,
      graph.label = label ∧ graph.dictionary = stateLayout.successors ∧
      GraphInputReads sourced.heap graph none successors ∧
      GraphSourceMemory after graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      childLayout.label = (fun node => label (some node)) ∧
      childLayout.tree = treeLayout.tree ∧ childLayout.dictionary = treeLayout.successors ∧
      ChildMemory after.owners after.heap childLayout
        (fun node => encodeNodes (fun n => label (some n)) (children node)) ∧
      (∀ node, sourced.heap (childLayout.cell node) = none) ∧
      readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference parents) ∧
      after.owners parents = some .parentDictionary ∧
      (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
      (∀ node : V, readSubscript after.heap (.reference parents) (.integer (label (some node))) =
        some (.integer (label (semanticParents node)))) ∧
      clockLayout.label = (fun node => label (some node)) ∧
      clockLayout.intervals = intervals ∧ clockLayout.reverse = reverse ∧
      Nonempty (TimestampStorage after.owners after.heap (.reference intervals) (.reference reverse)) ∧
      (∀ node : V, readSubscript after.heap (.reference intervals) (.integer (label (some node))) =
        some (.reference (clockLayout.cell node))) ∧
      (∀ node : V, after.owners (clockLayout.cell node) = some (.intervalList (label (some node)))) ∧
      (∀ node : V, after.heap (clockLayout.cell node) = some (.array [.integer (pre node),.integer (post node)])) := by
  classical
  have labelCovered : ∀ node : V, label (some node) ∈ nodes.map (fun node => label (some node)) ∨ label (some node) = 1 := by
    intro node
    rcases covered node with member | same
    · exact Or.inl (List.mem_map.mpr ⟨node,member,rfl⟩)
    · exact Or.inr (by simpa only [same] using rootLabel)
  obtain ⟨graph,successors,labelSame,graphAddress,beforeGraph,afterGraph,members⟩ :=
    sourceRedSeqRegistration_wholeRebuildGraphReads live init registration label injective labelCovered seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have graphRegistry : GraphCellRegistry after graph.dictionary := by
    simpa only [graphAddress] using storage.graph
  have graphMemory := graphRegistry_currentMemory graphRegistry afterGraph
  obtain ⟨childLayout,childLabel,childTree,childDictionary,children,childMemory,fresh⟩ :=
    sourceRedSeqRegistration_wholeRebuildDecodedChildMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨parents,semanticParents,parentField,parentOwner,parentTyped,parentReads⟩ :=
    sourceRedSeqRegistration_wholeRebuildDecodedParentMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  have completed := sourceRedSeqRegistration_wholeRebuildCompletedIntervals live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  have rows : ∀ node : V, ∃ row : Nat × Int × Int,
      readSubscript after.heap (.reference intervals) (.integer (label (some node))) = some (.reference row.1) ∧
      after.owners row.1 = some (.intervalList (label (some node))) ∧
      after.heap row.1 = some (.array [.integer row.2.1,.integer row.2.2]) := by
    intro node
    obtain ⟨cell,start,finish,read,owner,typed⟩ := completed node
    exact ⟨(cell,start,finish),read,owner,typed⟩
  let row := fun node => Classical.choose (rows node)
  have facts := fun node => Classical.choose_spec (rows node)
  let clockLayout : ClockLayout V := ⟨(fun node => label (some node)),
    (fun _ _ same => Option.some.inj (injective same)),intervals,reverse,(fun node => (row node).1)⟩
  exact ⟨graph,successors,childLayout,clockLayout,parents,children,semanticParents,
    (fun node => (row node).2.1),(fun node => (row node).2.2),labelSame,graphAddress,beforeGraph,graphMemory,members,
    childLabel,childTree,childDictionary,childMemory,fresh,parentField,parentOwner,parentTyped,parentReads,
    rfl,rfl,rfl,storage.core.clock,(fun node => (facts node).1),
    (fun node => (facts node).2.1),(fun node => (facts node).2.2)⟩

end LNF.Reducible.DfsD3
