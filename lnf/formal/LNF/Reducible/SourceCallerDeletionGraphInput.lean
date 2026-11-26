module

public import LNF.Reducible.SourceCallerGraphInputTransition

public section

/-! Whole actual deletion graph binding. Caught rollback restores membership,
while actual current enumeration is reconstructed rather than assumed equal. -/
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

theorem sourceRedSeqDeletionRun_caught_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root : Int} {source target : V} {outcome : SourceRedSeqDeletionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (run : SourceRedSeqDeletionRun layout capture root (graph.label (some source)) (graph.label (some target)) before after outcome)
    (caught : outcome ≠ .returned true) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a) := by
  have current := sourceRedSeqDeletionRun_result memory different domain run
  cases run with
  | accepted childField snapshot remove binder cleanup => exact False.elim (caught rfl)
  | caught snapshot remove binder reinsert crosscheck =>
    have data := sourceRedSeqDeletionRun_rejectionData memory snapshot remove binder reinsert crosscheck
    exact restoredGraphInputReads memory current.1 current.2 address reads data.2.2.1 data.2.2.2.2.1

theorem sourceRedSeqDeletionRun_protected_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root : Int} {source target : V} {outcome : SourceRedSeqDeletionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (scope : SourceProtectedDeletionDomain before layout root (graph.label (some source)) (graph.label (some target)) outcome)
    (run : SourceRedSeqDeletionRun layout capture root (graph.label (some source)) (graph.label (some target)) before after outcome) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔
        match outcome with
        | .returned true => (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)
        | _ => some b ∈ successors (some a) := by
  cases run with
  | accepted childField snapshot remove binder cleanup =>
    obtain ⟨parent,dictionary,unique,parentField,parentRead,nonTree,retained⟩ := scope rfl
    obtain ⟨current,graphReads,members⟩ := sourceRedSeqDeletionRun_protectedCleanup_semanticGraphInputReads
      memory domain childField snapshot address reads retained remove binder cleanup
    exact ⟨current,graphReads,by simpa using members⟩
  | @caught deleted restored reinserted after data result snapshot remove binder reinsert crosscheck =>
    have caught : sourceRedSeqDeletionOutcome result ≠ .returned true := by
      cases result <;> simp [sourceRedSeqDeletionOutcome]
    obtain ⟨current,graphReads,members⟩ := sourceRedSeqDeletionRun_caught_semanticGraphInputReads (root := root) memory different domain
      address reads (.caught snapshot remove binder reinsert crosscheck) caught
    exact ⟨current,graphReads,by cases result <;> simpa [sourceRedSeqDeletionOutcome] using members⟩

end LNF.Reducible.DfsD3
