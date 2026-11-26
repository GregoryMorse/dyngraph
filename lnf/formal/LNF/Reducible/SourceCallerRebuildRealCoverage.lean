module

public import LNF.Reducible.SourceRebuildSetupSeedRootCoverage

public section

/-! Bind root-list coverage to actual registration and chronological seed keys.
    Fixed vertex scope; finite native rebuild, no AFTER coverage certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_wholeRebuildRealCoverage {V : Type u}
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
    ∀ node : V, nativeIntSetContains after.heap (.reference visited) (label (some node)) = some true := by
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
  have visitation := sourceWholeRebuild_rootCoverage sourcedLive graphRegistry reads
    (by simpa only [labelSame] using virtualLabel) sourceTyped graphDictionary real actual
  intro node
  have keyMember : label (some node) ∈ keys := (keyCoverage _).mpr ⟨node,covered node,rfl⟩
  have rootMember : .integer (label (some node)) ∈ [Value.integer 1] ++
      (keys.filter (fun key => !decide (.integer key ∈ [Value.integer 1]))).map Value.integer := by
    by_cases original : .integer (label (some node)) ∈ [Value.integer 1]
    · exact List.mem_append.mpr (Or.inl original)
    · refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨label (some node),?_,rfl⟩))
      have different : label (some node) ≠ 1 := by simpa using original
      simp [List.mem_filter,keyMember,different]
  exact visitation (label (some node)) rootMember

end LNF.Reducible.DfsD3
