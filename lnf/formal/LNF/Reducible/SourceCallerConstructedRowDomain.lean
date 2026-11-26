module

public import LNF.Reducible.SourceRebuildConstructedRowDomain
import LNF.Reducible.SourceCallerWholeRebuildGraph

public section

/-! Actual registration, chronological paired seed edges, root argument and
    native rebuild derive current child/parent row reads for the fixed vertex
    scope. No AFTER reads, key enumeration or SourceOuterMemory are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_constructedRowDomain {V : Type u}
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
    ∃ childData parentData childOrder parentOrder current,
      SnapshotDictionaryLists after.heap treeLayout.successors childData childOrder ∧
      after.heap treeLayout.parents = some (.dictionary parentData parentOrder) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childData parentData ∧
      SourceRebuildConstructedKeys childData 0 current none ∧
      SnapshotChildParentConsistency childData parentData ∧
      SnapshotUniqueChildLists childData ∧
      ∀ node : V, ∃ cell values parent,
        readSubscript after.heap (.reference treeLayout.successors) (.integer (label (some node))) = some (.reference cell) ∧
        after.heap cell = some (.array values) ∧
        readSubscript after.heap (.reference treeLayout.parents) (.integer (label (some node))) = some parent := by
  have coveredLabels : ∀ node : V, label (some node) ∈ nodes.map (fun node => label (some node)) ∨ label (some node) = 1 := by
    intro node
    rcases covered node with member | equal
    · exact Or.inl (List.mem_map.mpr ⟨node,member,rfl⟩)
    · exact Or.inr (by simpa only [equal] using rootLabel)
  obtain ⟨graph,successors,labelSame,address,reads,members⟩ :=
    sourceRedSeqRegistration_sourcedGraphInputReads live init registration label injective coveredLabels seed sourceArgument
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,unusedEntries,unusedKeys,unusedTyped⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨entries,keys,seedTyped,order,keyScope⟩ := sourceRedSeqRegistration_seedRealKeys live rootLabel init registration seed
  have dictionaryTyped := (allocateOwned_existingObjects sourceArgument _ _ seedTyped).trans seedTyped
  have real : ∀ value ∈ [Value.integer 1] ++
      (keys.filter (fun key => !decide (Value.integer key ∈ [Value.integer 1]))).map Value.integer,
      ∃ node : V, value = .integer (graph.label (some node)) := by
    intro value member
    rw [labelSame]
    rcases List.mem_append.mp member with original | filtered
    · have equal : value = .integer 1 := by simpa using original
      exact ⟨root,by simpa only [rootLabel] using equal⟩
    · obtain ⟨key,member,equal⟩ := List.mem_map.mp filtered
      obtain ⟨node,scope,labelKey⟩ := (keyScope key).mp (List.mem_filter.mp member).1
      exact ⟨node,equal.symm.trans (congrArg Value.integer labelKey.symm)⟩
  have actual : SourceWholeRebuildRun treeLayout sources graph.dictionary allsources stack visited intervals reverse none sourced after := by
    simpa only [address] using run
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parents,visitedTyped,sameKeys,frontier,consistent,unique,rows⟩ :=
    sourceWholeRebuild_constructedRowDomain sourcedLive (by simpa only [address] using sourcedRegistry)
      reads (by simpa only [labelSame] using virtualLabel) sourceTyped
      (by simpa only [address] using dictionaryTyped) (fun key present => (order key).mpr present) real actual
  exact ⟨childData,parentData,childOrder,parentOrder,current,view,parents,visitedTyped,sameKeys,frontier,consistent,unique,
    by simpa only [labelSame] using rows⟩

end LNF.Reducible.DfsD3
