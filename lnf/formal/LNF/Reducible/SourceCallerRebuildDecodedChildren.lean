module

public import LNF.Reducible.SourceWholeRebuildChildFreshness
import LNF.Reducible.SourceCallerRebuildRealCoverage

public section

/-! Actual registration and chronological fixed-vertex seeds bind fresh rebuild
    child cells to lists of semantic real vertices. Jungle equality is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_wholeRebuildScopedPayloads {V : Type u}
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
    SourceRebuildScopedChildPayloadLabelDomain sourced.heap after label none := by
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
  have domain := sourceWholeRebuild_scopedChildPayloadLabelDomain sourcedLive graphRegistry reads
    (by simpa only [labelSame] using virtualLabel) sourceTyped graphDictionary real actual
  simpa only [labelSame] using domain

private theorem realOptions_someList {V : Type u} (nodes : List (Option V))
    (real : ∀ node ∈ nodes, node ≠ none) : ∃ values : List V, nodes = values.map some := by
  induction nodes with
  | nil => exact ⟨[],rfl⟩
  | cons node tail ih =>
    cases node with
    | none => exact False.elim (real none (by simp) rfl)
    | some value =>
      obtain ⟨values,same⟩ := ih (by intro node member; exact real node (by simp [member]))
      exact ⟨value :: values,by simp [same]⟩

theorem sourceRedSeqRegistration_wholeRebuildDecodedChildMemory {V : Type u}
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
    ∃ layout : ChildLayout V, layout.label = (fun node => label (some node)) ∧
      layout.tree = treeLayout.tree ∧ layout.dictionary = treeLayout.successors ∧
      ∃ children : V → List V,
        ChildMemory after.owners after.heap layout (fun node => encodeNodes (fun n => label (some n)) (children node)) ∧
        (∀ node, sourced.heap (layout.cell node) = none) := by
  classical
  have payloadDomain := sourceRedSeqRegistration_wholeRebuildScopedPayloads live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have fresh := (sourceWholeRebuild_reachableChildCellsFresh sourcedLive sourcedRegistry run).2
  obtain ⟨layout,labelSame,treeSame,dictionarySame,values,memory⟩ :=
    sourceRedSeqRegistration_wholeRebuildChildMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  have cellFresh : ∀ node, sourced.heap (layout.cell node) = none := by
    intro node
    apply fresh (layout.label node) (layout.cell node)
    simpa only [dictionarySame] using memory.cellRead node
  have decoded : ∀ node, ∃ children : List V,
      after.heap (layout.cell node) = some (.array (encodeNodes (fun n => label (some n)) children)) := by
    intro node
    obtain ⟨options,typed,real⟩ := sourceRebuildScopedChildPayloadLabelDomain_decoded payloadDomain
      (layout.cell node) (layout.label node) (cellFresh node) (memory.cellsOwned node)
    obtain ⟨children,same⟩ := realOptions_someList options real
    exact ⟨children,by simpa [same,encodeNodes,List.map_map,Function.comp_def] using typed⟩
  let children := fun node => Classical.choose (decoded node)
  have arrays := fun node => Classical.choose_spec (decoded node)
  exact ⟨layout,labelSame,treeSame,dictionarySame,children,
    ⟨memory.fieldRead,memory.dictionaryTyped,memory.cellRead,arrays,
      memory.treeOwned,memory.dictionaryOwned,memory.cellsOwned⟩,cellFresh⟩

end LNF.Reducible.DfsD3
