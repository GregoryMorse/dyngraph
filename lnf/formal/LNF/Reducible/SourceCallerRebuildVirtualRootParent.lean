module

public import LNF.Reducible.SourceWholeRebuildVirtualRootNil
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Actual fixed-vertex caller registration and chronological seeds bind the
    virtual-root Python None entry to the executed rebuild parent dictionary. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_wholeRebuildVirtualRootNil {V : Type u}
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
    SourceRebuildVirtualRootNil after.heap treeLayout.tree := by
  have labelCovered : ∀ node : V, label (some node) ∈ nodes.map (fun node => label (some node)) ∨ label (some node) = 1 := by
    intro node
    rcases covered node with member | same
    · exact Or.inl (List.mem_map.mpr ⟨node,member,rfl⟩)
    · exact Or.inr (by simpa only [same] using rootLabel)
  obtain ⟨graph,successors,labelSame,address,reads,members⟩ :=
    sourceRedSeqRegistration_sourcedGraphInputReads live init registration label injective labelCovered seed sourceArgument
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨entries,keys,seedDictionary,keyOrder,keyCoverage⟩ :=
    sourceRedSeqRegistration_seedRealKeys live rootLabel init registration seed
  have dictionaryTyped := (allocateOwned_existingObjects sourceArgument _ _ seedDictionary).trans seedDictionary
  have graphRegistry : GraphCellRegistry sourced graph.dictionary := by
    rw [address]; exact sourcedRegistry
  have graphDictionary : sourced.heap graph.dictionary = some (.dictionary entries keys) := by
    simpa only [address] using dictionaryTyped
  have actual : SourceWholeRebuildRun treeLayout sources graph.dictionary allsources stack visited intervals reverse none sourced after := by
    simpa only [address] using run
  have real : ∀ value ∈ [Value.integer 1] ++
      (keys.filter (fun key => !decide (.integer key ∈ [Value.integer 1]))).map Value.integer,
      ∃ node : V, value = .integer (graph.label (some node)) := by
    intro value member
    rcases List.mem_append.mp member with original | filtered
    · have same : value = .integer 1 := by simpa using original
      exact ⟨root,by simpa only [labelSame,rootLabel] using same⟩
    · obtain ⟨key,member,equal⟩ := List.mem_map.mp filtered
      obtain ⟨node,scope,same⟩ := (keyCoverage key).mp (List.mem_filter.mp member).1
      exact ⟨node,by simpa only [labelSame] using equal.symm.trans (congrArg Value.integer same.symm)⟩
  have domain := sourceWholeRebuild_virtualRootNil sourcedLive graphRegistry reads
    (by simpa only [labelSame] using virtualLabel) sourceTyped graphDictionary real actual
  exact domain

theorem sourceRedSeqRegistration_wholeRebuildVirtualRootParentRead {V : Type u}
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
    ∃ parents : Nat,
      readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference parents) ∧
      after.owners parents = some .parentDictionary ∧
      (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
      readSubscript after.heap (.reference parents) (.integer 0) = some .none := by
  have domain := sourceRedSeqRegistration_wholeRebuildVirtualRootNil live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  obtain ⟨view,entry⟩ := domain
  have owned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) view.fieldRead
  exact ⟨view.address,view.fieldRead,owned,⟨view.entries,view.order,view.dictionary⟩,
    (parentDictionary_lookup view 0).trans entry⟩

end LNF.Reducible.DfsD3
