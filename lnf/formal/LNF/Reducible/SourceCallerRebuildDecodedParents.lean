module

public import LNF.Reducible.SourceWholeRebuildParentLabels
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Fixed-vertex registration and chronological caller seeds produce decoded
    parent dictionary rows. A virtual parent is encoded as integer zero, distinct
    from the constructor's Python None. Jungle correspondence remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_wholeRebuildParentPayloadLabels {V : Type u}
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
    SourceRebuildParentPayloadLabelDomain after.heap treeLayout.tree label := by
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
  have domain := sourceWholeRebuild_parentPayloadLabelDomain sourcedLive graphRegistry reads
    (by simpa only [labelSame] using virtualLabel) sourceTyped graphDictionary real actual
  simpa only [labelSame] using domain

theorem sourceRedSeqRegistration_wholeRebuildDecodedParentMemory {V : Type u}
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
    ∃ parents : Nat, ∃ semanticParents : V → Option V,
      readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference parents) ∧
      after.owners parents = some .parentDictionary ∧
      (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
      ∀ node : V, readSubscript after.heap (.reference parents) (.integer (label (some node))) =
        some (.integer (label (semanticParents node))) := by
  classical
  have domain := sourceRedSeqRegistration_wholeRebuildParentPayloadLabels live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have rows := sourceRedSeqRegistration_wholeRebuildNativeRows live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨view,range⟩ := domain
  have owned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) view.fieldRead
  have decoded : ∀ node : V, ∃ parent : Option V,
      readSubscript after.heap (.reference view.address) (.integer (label (some node))) =
        some (.integer (label parent)) := by
    intro node
    obtain ⟨child,values,parents,parent,interval,start,post,childRead,childOwned,childTyped,
      parentField,parentRead,intervalRead,intervalOwned,intervalTyped⟩ := rows node
    obtain ⟨semanticParent,sameLabel⟩ := sourceRebuildParentPayloadLabelDomain_decoded ⟨view,range⟩ parentField parentRead
    have sameAddress : parents = view.address := Value.reference.inj
      (Option.some.inj (parentField.symm.trans view.fieldRead))
    exact ⟨semanticParent,by simpa only [sameAddress,sameLabel] using parentRead⟩
  let semanticParents := fun node => Classical.choose (decoded node)
  exact ⟨view.address,semanticParents,view.fieldRead,owned,⟨view.entries,view.order,view.dictionary⟩,
    fun node => Classical.choose_spec (decoded node)⟩

end LNF.Reducible.DfsD3
