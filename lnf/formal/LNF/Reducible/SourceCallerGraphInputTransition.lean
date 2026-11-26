module

public import LNF.Reducible.SourceCallerSemanticDeletionScope
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Recover actual successor lists in the current native set enumeration.
Every current integer gets a real semantic preimage from actual edit membership;
no inverse-label or AFTER graph-read premise is supplied. -/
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

theorem sourceCallerEdgeRun_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {method : NativeGraphSetMethod} {source target : V}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors
      (graph.label (some source)) (graph.label (some target)) before after) :
    ∃ current : Option V → List (Option V),
      GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        if method = .add then (a = source ∧ b = target) ∨ some b ∈ successors (some a)
        else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a) := by
  classical
  have currentMemory := sourceJointCallerMemory_edge memory run
  have currentDomain := sourceCallerEdgeRun_graphDomain memory domain run
  have semantic := sourceCallerEdgeRun_semanticRows memory domain address reads run
  have beforeRead : ∀ node : V, readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some node))) =
      some (.reference (graph.cell (some node))) := by
    intro node
    simpa only [address] using reads.cellRead (some node) (by simp)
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
  have laws := (sourceCallerEdgeRun_rowMembership memory domain.unique run).1
  have rows : ∀ node : V, ∃ children : List (Option V),
      after.heap (graph.cell (some node)) = some (.set (encodeNodes graph.label children)) ∧
      ∀ child ∈ children, child ≠ none := by
    intro node
    obtain ⟨values,unique,typed⟩ := currentDomain.rows layout.successors (Or.inl rfl)
      (graph.label (some node)) (graph.cell (some node)) (semantic.1 node)
    have preimages : ∀ candidate ∈ values, ∃ child : V, graph.label (some child) = candidate := by
      intro candidate member
      have native : nativeSetMembers after.heap (graph.cell (some node)) candidate := by
        simp [nativeSetMembers,nativeIntSetContains,typed,member]
      have alternatives := (laws _ _ candidate (beforeRead node)).mp native
      by_cases adding : method = .add
      · rw [ite_eq_left adding] at alternatives
        rcases alternatives with point | old
        · exact ⟨target,point.2.symm⟩
        · exact oldPreimage node candidate old
      · rw [ite_eq_right adding] at alternatives
        exact oldPreimage node candidate alternatives.2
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
    | some node => simpa only [address] using semantic.1 node
  · intro node real
    cases node with
    | none => exact False.elim (real rfl)
    | some node => exact currentSets node
  · intro node real child member
    cases node with
    | none => exact False.elim (real rfl)
    | some node => exact (Classical.choose_spec (rows node)).2 child member
  · intro a b
    have membership : nativeSetMembers after.heap (graph.cell (some a)) (graph.label (some b)) ↔
        some b ∈ current (some a) := by
      simpa [nativeSetMembers,nativeIntSetContains,currentSets a] using
        encodeNodes_member graph.label graph.injective (some b) (current (some a))
    exact membership.symm.trans (semantic.2 a b)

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

theorem sourceRedSeqDeletionBinderRun_graphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {outcome : SourceLnfDeletionOutcome} {data : DfsSnapshotPayload}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (snapshotReads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after outcome) :
    GraphInputReads after.heap graph none successors := by
  exact graphFrame_graphInputReads memory address graphReads
    (sourceRedSeqDeletionBinderRun_result memory childField snapshotReads run).2.1

private theorem graphFrame_retained {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {root : Int} {nodes : List Int} (memory : SourceJointCallerMemory before layout)
    (retained : ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (frame : GraphPayloadFrame before after) :
    ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers after.heap cell neighbor := by
  intro node member
  rcases retained node member with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
  · exact Or.inl root
  · have owner := sourceCallerGraphReference_owned memory selected read
    have cellFrame := (frame _ _ owner (by simp [GraphPayloadRegion,graphSuccessorRole])).1
    have dictionaryFrame : after.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
      · exact (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    exact Or.inr ⟨dictionary,cell,neighbor,selected,
      by simpa only [readSubscript,dictionaryFrame] using read,
      by simpa only [nativeSetMembers,nativeIntSetContains,cellFrame] using incident⟩

theorem sourceRedSeqDeletionRun_protectedCleanup_semanticGraphInputReads {V : Type u}
    {before deleted bound after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root : Int} {source target : V} {data : DfsSnapshotPayload}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (snapshotReads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = root ∨ ∃ dictionary cell neighbor,
      ((dictionary = layout.successors ∧ (node ≠ graph.label (some source) ∨ neighbor ≠ graph.label (some target))) ∨
       (dictionary = layout.predecessors ∧ (node ≠ graph.label (some target) ∨ neighbor ≠ graph.label (some source)))) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors
      (graph.label (some source)) (graph.label (some target)) before deleted)
    (binder : SourceRedSeqDeletionBinderRun layout capture (graph.label (some source)) (graph.label (some target)) deleted bound .returnedNone)
    (cleanup : SourceCallerDeletionCleanupLoop layout root [graph.label (some source),graph.label (some target)] bound after) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a) := by
  obtain ⟨current,deletedGraph,member⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address graphReads remove
  have deletedMemory := sourceJointCallerMemory_edge memory remove
  have deletedSnapshot := sourceCallerEdgeRun_dfsReads snapshotReads remove
  obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
  have tree := sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial
  have deletedChild : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
    simpa only [readAttribute,tree] using childField
  have result := sourceRedSeqDeletionBinderRun_result deletedMemory deletedChild deletedSnapshot binder
  have boundGraph := sourceRedSeqDeletionBinderRun_graphInputReads deletedMemory deletedChild deletedSnapshot address deletedGraph binder
  have deletedRetained := sourceCallerRemoval_survivingIncidence memory domain.unique retained remove
  have boundRetained := graphFrame_retained deletedMemory deletedRetained result.2.1
  have same := sourceCallerDeletionCleanupLoop_nonisolated result.1 boundRetained cleanup
  subst after
  exact ⟨current,boundGraph,by simpa using member⟩

end LNF.Reducible.DfsD3
