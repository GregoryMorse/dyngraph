module

public import LNF.Reducible.SourceCallerInsertionGraphInput

public section

/-! Chronological graph binding over complete actual mixed caller histories.
Endpoint labels and BEFORE native scopes are input; intermediate graph reads
and semantic edge transitions are derived, not supplied as certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

inductive SourceSemanticCallerEvent (V : Type u) where
  | insertion (source target : V) (outcome : SourceRedSeqInsertionOutcome)
  | deletion (source target : V) (outcome : SourceRedSeqDeletionOutcome)

inductive SourceSemanticFixedVertexCallsDomain {V : Type u}
    (graph : GraphSourceLayout (Option V)) (layout : SourceRedSeqStateLayout) :
    List (SourceSemanticCallerEvent V) → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceSemanticFixedVertexCallsDomain graph layout [] state state
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
      {events : List (SourceSemanticCallerEvent V)}
      (head : SourceRedSeqInsertionRun layout capture (graph.label (some source)) (graph.label (some target)) before middle outcome)
      (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some source))) = some (.reference successor))
      (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer (graph.label (some target))) = some (.reference predecessor))
      (sourceAbsent : nativeIntSetContains before.heap (.reference successor) (graph.label (some target)) = some false)
      (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) (graph.label (some source)) = some false)
      (retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨
        ∃ dictionary cell neighbor, (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor)
      (rest : SourceSemanticFixedVertexCallsDomain graph layout events middle after) :
      SourceSemanticFixedVertexCallsDomain graph layout (.insertion source target outcome :: events) before after
  | deletion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {outcome : SourceRedSeqDeletionOutcome} {events : List (SourceSemanticCallerEvent V)}
      (head : SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) before middle outcome)
      (scope : SourceProtectedDeletionDomain before layout 1 (graph.label (some source)) (graph.label (some target)) outcome)
      (rest : SourceSemanticFixedVertexCallsDomain graph layout events middle after) :
      SourceSemanticFixedVertexCallsDomain graph layout (.deletion source target outcome :: events) before after

@[expose] def sourceSemanticInsertionEdges {V : Type u} (outcome : SourceRedSeqInsertionOutcome)
    (source target : V) (edges : V → V → Prop) (a b : V) : Prop :=
  match outcome with
  | .returned false => edges a b
  | _ => (a = source ∧ b = target) ∨ edges a b

@[expose] def sourceSemanticDeletionEdges {V : Type u} (outcome : SourceRedSeqDeletionOutcome)
    (source target : V) (edges : V → V → Prop) (a b : V) : Prop :=
  match outcome with
  | .returned true => (a ≠ source ∨ b ≠ target) ∧ edges a b
  | _ => edges a b

inductive SourceSemanticCompleteCallsTrace {V : Type u} :
    List (SourceSemanticCallerEvent V) → (Option V → List (Option V)) →
      (Option V → List (Option V)) → Prop where
  | done (successors : Option V → List (Option V)) : SourceSemanticCompleteCallsTrace [] successors successors
  | insertion {source target : V} {outcome : SourceRedSeqInsertionOutcome}
      {events : List (SourceSemanticCallerEvent V)} {previous current final : Option V → List (Option V)}
      (step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticInsertionEdges outcome source target (fun a b => some b ∈ previous (some a)) a b)
      (rest : SourceSemanticCompleteCallsTrace events current final) :
      SourceSemanticCompleteCallsTrace (.insertion source target outcome :: events) previous final
  | deletion {source target : V} {outcome : SourceRedSeqDeletionOutcome}
      {events : List (SourceSemanticCallerEvent V)} {previous current final : Option V → List (Option V)}
      (step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticDeletionEdges outcome source target (fun a b => some b ∈ previous (some a)) a b)
      (rest : SourceSemanticCompleteCallsTrace events current final) :
      SourceSemanticCompleteCallsTrace (.deletion source target outcome :: events) previous final

theorem sourceSemanticFixedVertexCallsDomain_completeCalls {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {events : List (SourceSemanticCallerEvent V)}
    (legal : SourceSemanticFixedVertexCallsDomain graph layout events before after) :
    ∃ calls : SourceRedSeqCompleteCallsHistory layout before after,
      SourceFixedVertexCompleteCallsDomain layout calls := by
  induction legal with
  | done state => exact ⟨.done state,.done state⟩
  | insertion head sourceRead targetRead sourceAbsent targetAbsent retained rest ih =>
    obtain ⟨tail,scope⟩ := ih
    exact ⟨.insertion head tail,.insertion (head := head) (tail := tail) sourceRead targetRead sourceAbsent targetAbsent retained scope⟩
  | deletion head guard rest ih =>
    obtain ⟨tail,scope⟩ := ih
    exact ⟨.deletion head tail,.deletion (head := head) (tail := tail) guard scope⟩

theorem sourceRedSeqCompleteCallsHistory_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {events : List (SourceSemanticCallerEvent V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (legal : SourceSemanticFixedVertexCallsDomain graph layout events before after) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      SourceSemanticCompleteCallsTrace events successors current := by
  induction legal generalizing successors with
  | done state => exact ⟨successors,reads,.done successors⟩
  | @insertion before middle after capture source target successor predecessor outcome events head sourceRead targetRead sourceAbsent targetAbsent retained rest ih =>
    have graphSourceRead : readSubscript before.heap (.reference layout.successors)
        (.integer (graph.label (some source))) = some (.reference (graph.cell (some source))) := by
      simpa only [address] using reads.cellRead (some source) (by simp)
    have same : successor = graph.cell (some source) := Value.reference.inj (Option.some.inj (sourceRead.symm.trans graphSourceRead))
    subst successor
    obtain ⟨current,currentReads,members⟩ := sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads
      (source := source) (target := target) memory different domain address reads
      targetRead sourceAbsent targetAbsent retained head
    obtain ⟨final,finalReads,trace⟩ := ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_graphDomain memory different domain head) currentReads
    have step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticInsertionEdges outcome source target (fun a b => some b ∈ successors (some a)) a b := by
      cases outcome with
      | returned verdict => cases verdict <;> simpa [sourceSemanticInsertionEdges] using members
      | falsePositive diagnostic => simpa [sourceSemanticInsertionEdges] using members
      | irreducibleError => simpa [sourceSemanticInsertionEdges] using members
    exact ⟨final,finalReads,.insertion step trace⟩
  | @deletion before middle after capture source target outcome events head scope rest ih =>
    obtain ⟨current,currentReads,members⟩ := sourceRedSeqDeletionRun_protected_semanticGraphInputReads
      (source := source) (target := target) memory different domain address reads scope head
    have currentState := sourceRedSeqDeletionRun_result memory different domain head
    obtain ⟨final,finalReads,trace⟩ := ih currentState.1 currentState.2 currentReads
    have step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticDeletionEdges outcome source target (fun a b => some b ∈ successors (some a)) a b := by
      cases outcome with
      | returned verdict => cases verdict <;> simpa [sourceSemanticDeletionEdges] using members
      | falsePositive nativeSource nativeTarget diagnostic => simpa [sourceSemanticDeletionEdges] using members
    exact ⟨final,finalReads,.deletion step trace⟩

theorem sourceRedSeqStateRun_semanticCalls_firstFiveGraphReads {V : Type u}
    {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {events : List (SourceSemanticCallerEvent V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads initialized.heap graph none successors)
    (virtualLabel : graph.label none = 0)
    (legal : SourceSemanticFixedVertexCallsDomain graph layout events initialized after) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      SourceSemanticCompleteCallsTrace events successors current ∧
      ∃ childCell intervalCell : Option V → Nat,
        readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
        readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
        (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
        (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
        (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  obtain ⟨current,currentReads,trace⟩ := sourceRedSeqCompleteCallsHistory_semanticGraphInputReads
    memory different domain address reads legal
  obtain ⟨calls,scope⟩ := sourceSemanticFixedVertexCallsDomain_completeCalls legal
  have fields := sourceRedSeqStateRun_fixedVertexCompleteCalls_firstFiveReads live init address reads virtualLabel scope
  exact ⟨current,currentReads,trace,fields⟩

end LNF.Reducible.DfsD3
