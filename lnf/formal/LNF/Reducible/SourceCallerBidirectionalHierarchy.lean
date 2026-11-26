module

public import LNF.Reducible.SourceWholeRebuildParentChildReverse
import LNF.Reducible.SourceCallerConstructedGraphHierarchy

public section

/-! Actual caller tree has both directions of child/parent incidence. Native
    final payloads are decoded through the same owned memory, including None.
    This certificate does not assert acyclicity or clock/Jungle semantics. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem graphHierarchy_parentChildReverse {N : Type u}
    {after : OwnedHeap} {layout : ChildLayout N} {parents : Nat} {root : N} {tree : HybridTree N}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int}
    (hierarchy : GraphHierarchy after layout parents root tree)
    (view : SnapshotDictionaryLists after.heap layout.dictionary childData childOrder)
    (typed : after.heap parents = some (.dictionary parentData parentOrder))
    (reverseIncidence : SnapshotParentChildReverse childData parentData) :
    ∀ target source, tree.parent target = some source → target ∈ tree.children source := by
  intro target source parent
  have read := hierarchy.hierarchy.parentReads target
  have nativeParent : parentData (layout.label target) = some (.integer (layout.label source)) := by
    simpa only [readSubscript,typed,parent,sourceNodeValue] using read
  obtain ⟨values,row,member⟩ := reverseIncidence _ _ nativeParent
  have entry : snapshotStoredEntries after.heap layout.dictionary (layout.label source) =
      some (.reference (layout.cell source)) := by
    simpa only [readSubscript,view.typed] using hierarchy.hierarchy.children.cellRead source
  obtain ⟨cell,stored,reference,cellTyped,actual⟩ := view.cells _ _ entry
  have cellSame : layout.cell source = cell := Value.reference.inj reference
  have valuesSame : stored = encodeNodes layout.label (tree.children source) := by
    apply Object.array.inj
    exact Option.some.inj (cellTyped.symm.trans (by
      simpa only [cellSame,encodedChildren] using hierarchy.hierarchy.children.arrays source))
  have rowSame : values = stored := Option.some.inj (row.symm.trans actual)
  rw [rowSame,valuesSame] at member
  obtain ⟨node,member,equal⟩ := List.mem_map.mp member
  have nodeSame : node = target := layout.label_injective (Value.integer.inj equal)
  simpa only [nodeSame] using member

theorem sourceRedSeqRegistration_constructedBidirectionalHierarchy {V : Type u}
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
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧
      GraphHierarchy after childLayout parents none tree ∧
      (∀ node, tree.parent node = none ↔ node = none) ∧
      (∀ target source, tree.parent target = some source ↔ target ∈ tree.children source) := by
  obtain ⟨childLayout,parents,tree,labelSame,treeSame,dictionarySame,hierarchy,nilOnlyRoot⟩ :=
    sourceRedSeqRegistration_constructedGraphHierarchy live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parentTyped,_,_,_,_,_,reverseIncidence⟩ :=
    sourceWholeRebuild_parentChildReverse sourcedLive sourcedRegistry run
  have parentAddress : parents = treeLayout.parents := by
    cases run with
    | rebuild setup seedRun loop returnTuple =>
      have constructedStorage := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seedRun
      have history := sourceRebuildWhile_history constructedStorage loop
      obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seedRun
      have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
      have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
      have field : readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference treeLayout.parents) := by
        simp [readAttribute,finalAttributes,constructorAttributes,attributePut]
      have actual := hierarchy.hierarchy.parentField
      rw [treeSame] at actual
      exact Value.reference.inj (Option.some.inj (actual.symm.trans field))
  have decodedReverse := graphHierarchy_parentChildReverse hierarchy
    (by simpa only [dictionarySame] using view) (by simpa only [parentAddress] using parentTyped) reverseIncidence
  refine ⟨childLayout,parents,tree,labelSame,treeSame,dictionarySame,hierarchy,nilOnlyRoot,?_⟩
  intro target source
  refine ⟨decodedReverse target source,?_⟩
  intro member
  apply hierarchy.consistent source target
  exact List.mem_map.mpr ⟨target,member,rfl⟩

end LNF.Reducible.DfsD3
