module

public import LNF.Reducible.SourceCallerDeletionGraphInput
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Actual fixed-vertex insertion graph binding for every caller outcome.
Rejected rollback recovers membership, not enumeration order. Error and
false-positive diagnostic branches retain the inserted graph. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem realEnumeration {V : Type u} (label : Option V → Int)
    (values : List Int) (preimages : ∀ value ∈ values, ∃ node : V, label (some node) = value) :
    ∃ nodes : List (Option V), encodeNodes label nodes = values.map Value.integer ∧
      ∀ node ∈ nodes, node ≠ none := by
  induction values with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons value values ih =>
    obtain ⟨node,same⟩ := preimages value (by simp)
    obtain ⟨tail,encoded,real⟩ := ih (fun value member => preimages value (by simp [member]))
    refine ⟨some node :: tail,?_,?_⟩
    · simp only [encodeNodes,List.map_cons] at encoded ⊢
      rw [same,encoded]
    · intro child member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · simp
      · exact real child member

private theorem restoredGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (currentMemory : SourceJointCallerMemory after layout)
    (currentDomain : SourceCallerGraphDomain after layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (dictionary : after.heap layout.successors = before.heap layout.successors)
    (members : ∀ cell, before.owners cell = some graphSuccessorRole →
      nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a) := by
  classical
  have beforeRead : ∀ node : V, readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some node))) =
      some (.reference (graph.cell (some node))) := by
    intro node
    simpa only [address] using reads.cellRead (some node) (by simp)
  have currentRead : ∀ node : V, readSubscript after.heap (.reference layout.successors) (.integer (graph.label (some node))) =
      some (.reference (graph.cell (some node))) := by
    intro node
    simpa only [readSubscript,dictionary] using beforeRead node
  have sameMembers : ∀ node : V,
      nativeSetMembers after.heap (graph.cell (some node)) = nativeSetMembers before.heap (graph.cell (some node)) := by
    intro node
    exact members _ (sourceCallerGraphReference_owned memory (Or.inl rfl) (beforeRead node))
  have oldPreimage : ∀ (node : V) (candidate : Int),
      nativeSetMembers before.heap (graph.cell (some node)) candidate →
      ∃ child : V, graph.label (some child) = candidate := by
    intro node candidate member
    have encoded : .integer candidate ∈ encodeNodes graph.label (successors (some node)) := by
      simpa [nativeSetMembers,nativeIntSetContains,reads.sets (some node) (by simp)] using member
    obtain ⟨child,member,same⟩ := List.mem_map.mp encoded
    have real := reads.realChildren (some node) (by simp) child member
    cases child with
    | none => exact False.elim (real rfl)
    | some child => exact ⟨child,Value.integer.inj same⟩
  have rows : ∀ node : V, ∃ children : List (Option V),
      after.heap (graph.cell (some node)) = some (.set (encodeNodes graph.label children)) ∧
      ∀ child ∈ children, child ≠ none := by
    intro node
    obtain ⟨values,unique,typed⟩ := currentDomain.rows layout.successors (Or.inl rfl)
      (graph.label (some node)) (graph.cell (some node)) (currentRead node)
    have preimages : ∀ candidate ∈ values, ∃ child : V, graph.label (some child) = candidate := by
      intro candidate member
      have native : nativeSetMembers after.heap (graph.cell (some node)) candidate := by
        simp [nativeSetMembers,nativeIntSetContains,typed,member]
      rw [sameMembers node] at native
      exact oldPreimage node candidate native
    obtain ⟨children,encoded,real⟩ := realEnumeration graph.label values preimages
    exact ⟨children,by rw [encoded]; exact typed,real⟩
  let current : Option V → List (Option V) := fun node =>
    match node with
    | none => []
    | some node => Classical.choose (rows node)
  have currentSets : ∀ node : V, after.heap (graph.cell (some node)) =
      some (.set (encodeNodes graph.label (current (some node)))) :=
    fun node => (Classical.choose_spec (rows node)).1
  refine ⟨current,⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [address] using currentMemory.storage.successors.typed
  · intro node real
    cases node with
    | none => exact False.elim (real rfl)
    | some node => simpa only [address] using currentRead node
  · intro node real
    cases node with
    | none => exact False.elim (real rfl)
    | some node => exact currentSets node
  · intro node real child member
    cases node with
    | none => exact False.elim (real rfl)
    | some node => exact (Classical.choose_spec (rows node)).2 child member
  · intro a b
    have now : nativeSetMembers after.heap (graph.cell (some a)) (graph.label (some b)) ↔
        some b ∈ current (some a) := by
      simpa [nativeSetMembers,nativeIntSetContains,currentSets a] using
        encodeNodes_member graph.label graph.injective (some b) (current (some a))
    have previous : nativeSetMembers before.heap (graph.cell (some a)) (graph.label (some b)) ↔
        some b ∈ successors (some a) := by
      simpa [nativeSetMembers,nativeIntSetContains,reads.sets (some a) (by simp)] using
        encodeNodes_member graph.label graph.injective (some b) (successors (some a))
    rw [sameMembers a] at now
    exact now.symm.trans previous

private theorem graphFrame_graphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (frame : GraphPayloadFrame before after) : GraphInputReads after.heap graph none successors := by
  have dictionary := (frame _ _ memory.storage.successors.owned
    (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have cells : ∀ node : Option V, node ≠ none → after.heap (graph.cell node) = before.heap (graph.cell node) := by
    intro node real
    have read : readSubscript before.heap (.reference layout.successors) (.integer (graph.label node)) =
        some (.reference (graph.cell node)) := by
      simpa only [address] using reads.cellRead node real
    have owned := sourceCallerGraphReference_owned memory (Or.inl rfl) read
    exact (frame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  refine ⟨?_,?_,?_,reads.realChildren⟩
  · simpa only [address,dictionary] using reads.dictionary
  · intro node real
    simpa only [readSubscript,address,dictionary] using reads.cellRead node real
  · intro node real
    exact (cells node real).trans (reads.sets node real)

theorem sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {source target : V} {predecessor : Nat}
    {outcome : SourceRedSeqInsertionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (targetRead : readSubscript before.heap (.reference layout.predecessors)
      (.integer (graph.label (some target))) = some (.reference predecessor))
    (sourceAbsent : nativeIntSetContains before.heap (.reference (graph.cell (some source)))
      (graph.label (some target)) = some false)
    (targetAbsent : nativeIntSetContains before.heap (.reference predecessor)
      (graph.label (some source)) = some false)
    (retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨
      ∃ dictionary cell neighbor, (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceRedSeqInsertionRun layout capture (graph.label (some source))
      (graph.label (some target)) before after outcome) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        match outcome with
        | .returned false => some b ∈ successors (some a)
        | _ => (a = source ∧ b = target) ∨ some b ∈ successors (some a) := by
  have sourceRead : readSubscript before.heap (.reference layout.successors)
      (.integer (graph.label (some source))) = some (.reference (graph.cell (some source))) := by
    simpa only [address] using graphReads.cellRead (some source) (by simp)
  have present : ∀ node ∈ [graph.label (some source),graph.label (some target)],
      readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · simp [sourceRead]
    · have read : readSubscript before.heap (.reference layout.successors)
          (.integer (graph.label (some target))) = some (.reference (graph.cell (some target))) := by
        simpa only [address] using graphReads.cellRead (some target) (by simp)
      simp [read]
  have finalMemory := sourceRedSeqInsertionRun_memory memory run
  have finalDomain := sourceRedSeqInsertionRun_graphDomain memory different domain run
  cases run with
  | rejected register insert rollback cleanup =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have withdrawnMemory := (sourceRedSeqInsertionRollbackRun_result insertedMemory rollback).1
    have remaining := sourceRedSeqInsertionRollbackRun_retainedIncidence memory sourceRead targetRead
      sourceAbsent targetAbsent retained insert rollback
    have cleanupSame := sourceCallerInsertionCleanupLoop_nonisolated withdrawnMemory remaining cleanup
    subst_vars
    have recovered := sourceRedSeqInsertionRollbackRun_graphMembership memory sourceRead targetRead
      sourceAbsent targetAbsent insert rollback
    have dictionaries := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
    obtain ⟨entries,order,typed⟩ := memory.storage.successors.typed
    have dictionary := dictionaries.1.trans (sourceCallerEdgeRun_dictionaryFrame typed insert)
    exact restoredGraphInputReads memory finalMemory finalDomain address graphReads dictionary recovered
  | accepted register insert reads probe applyOperands apply =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address graphReads insert
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    have frame := graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2)
    exact ⟨current,graphFrame_graphInputReads insertedMemory address currentReads frame,by simpa using members⟩
  | applyError register insert reads probe applyOperands apply =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address graphReads insert
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    have frame := graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2)
    exact ⟨current,graphFrame_graphInputReads insertedMemory address currentReads frame,by simpa using members⟩
  | falsePositive register insert reads probe restore crosscheck =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address graphReads insert
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    have frame := graphPayloadFrame_trans restored.2.2.2.1 checked.2.2.1
    exact ⟨current,graphFrame_graphInputReads insertedMemory address currentReads frame,by simpa using members⟩

theorem sourceRedSeqInsertionRun_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {outcome : SourceRedSeqInsertionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (absent : some target ∉ successors (some source))
    (run : SourceRedSeqInsertionRun layout capture (graph.label (some source))
      (graph.label (some target)) before after outcome) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        match outcome with
        | .returned false => some b ∈ successors (some a)
        | _ => (a = source ∧ b = target) ∨ some b ∈ successors (some a) := by
  classical
  have sourceRead : readSubscript before.heap (.reference layout.successors)
      (.integer (graph.label (some source))) = some (.reference (graph.cell (some source))) := by
    simpa only [address] using reads.cellRead (some source) (by simp)
  have targetSucc : readSubscript before.heap (.reference layout.successors)
      (.integer (graph.label (some target))) = some (.reference (graph.cell (some target))) := by
    simpa only [address] using reads.cellRead (some target) (by simp)
  have nativeAbsent : Value.integer (graph.label (some target)) ∉ encodeNodes graph.label (successors (some source)) := by
    intro member
    exact absent ((encodeNodes_member graph.label graph.injective (some target) (successors (some source))).mp member)
  have sourceAbsent : nativeIntSetContains before.heap (.reference (graph.cell (some source)))
      (graph.label (some target)) = some false := by
    simp [nativeIntSetContains,reads.sets (some source) (by simp),nativeAbsent]
  have present := (domain.paired (graph.label (some target))).symm.trans
    (sourceGraphKeyContains_reference memory.storage.successors.typed targetSucc)
  obtain ⟨predecessor,targetRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
  have targetNot : ¬ nativeSetMembers before.heap predecessor (graph.label (some source)) := by
    intro member
    have contradiction := (domain.reciprocal sourceRead targetRead).mpr member
    simp [nativeSetMembers,sourceAbsent] at contradiction
  obtain ⟨cell,values,value,owned,typed⟩ := memory.storage.predecessors.cells _ _ targetRead
  have same := Value.reference.inj value
  subst cell
  have targetAbsent : nativeIntSetContains before.heap (.reference predecessor) (graph.label (some source)) = some false := by
    by_cases member : Value.integer (graph.label (some source)) ∈ values
    · exact False.elim (targetNot (by simp [nativeSetMembers,nativeIntSetContains,typed,member]))
    · simp [nativeIntSetContains,typed,member]
  have incident := sourceCallerNativeParent_rootOrIncident memory domain address reads edges onlyRoot rootLabel
  have retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨
      ∃ dictionary cell neighbor, (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact incident source
    · exact incident target
  obtain ⟨current,currentReads,members⟩ := sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads
    (source := source) (target := target) memory different domain address reads
    targetRead sourceAbsent targetAbsent retained run
  refine ⟨current,currentReads,?_⟩
  cases outcome with
  | returned verdict => cases verdict <;> simpa using members
  | falsePositive diagnostic => simpa using members
  | irreducibleError => simpa using members

end LNF.Reducible.DfsD3
