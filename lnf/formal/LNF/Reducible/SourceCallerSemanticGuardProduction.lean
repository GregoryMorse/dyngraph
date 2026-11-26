module

public import LNF.Reducible.SourceCallerChronologicalGraphInput

public section

/-! Native scope from chronological semantic BEFORE guards. The event relation
is advanced by the exact outcome rules; actual intermediate graph reads are
derived. Jungle correspondence and source execution existence stay separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerInsertion_semanticNativeGuards {V : Type u}
    {before : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (absent : some target ∉ successors (some source)) :
    ∃ predecessor,
      readSubscript before.heap (.reference layout.predecessors)
        (.integer (graph.label (some target))) = some (.reference predecessor) ∧
      nativeIntSetContains before.heap (.reference (graph.cell (some source)))
        (graph.label (some target)) = some false ∧
      nativeIntSetContains before.heap (.reference predecessor)
        (graph.label (some source)) = some false ∧
      (∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨
        ∃ dictionary cell neighbor, (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor) := by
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
  exact ⟨predecessor,targetRead,sourceAbsent,targetAbsent,retained⟩

@[expose] def sourceSemanticCallsEdges {V : Type u} (events : List (SourceSemanticCallerEvent V))
    (edges : V → V → Prop) : V → V → Prop :=
  match events with
  | [] => edges
  | .insertion source target outcome :: rest =>
      sourceSemanticCallsEdges rest (sourceSemanticInsertionEdges outcome source target edges)
  | .deletion source target outcome :: rest =>
      sourceSemanticCallsEdges rest (sourceSemanticDeletionEdges outcome source target edges)

inductive SourceSemanticJungleCallsDomain {V : Type u}
    (graph : GraphSourceLayout (Option V)) (layout : SourceRedSeqStateLayout) (root : V) :
    List (SourceSemanticCallerEvent V) → (V → V → Prop) → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) (edges : V → V → Prop) : SourceSemanticJungleCallsDomain graph layout root [] edges state state
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {outcome : SourceRedSeqInsertionOutcome} {events : List (SourceSemanticCallerEvent V)}
      {relation : V → V → Prop} {C : Configuration V}
      (head : SourceRedSeqInsertionRun layout capture (graph.label (some source)) (graph.label (some target)) before middle outcome)
      (edges : ∀ a b, C.edge a b → relation a b)
      (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
      (absent : ¬ relation source target)
      (rest : SourceSemanticJungleCallsDomain graph layout root events
        (sourceSemanticInsertionEdges outcome source target relation) middle after) :
      SourceSemanticJungleCallsDomain graph layout root (.insertion source target outcome :: events) relation before after
  | deletion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {outcome : SourceRedSeqDeletionOutcome} {events : List (SourceSemanticCallerEvent V)}
      {relation : V → V → Prop} {C : Configuration V} {parentAddress : Nat} {parent : Int}
      (head : SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) before middle outcome)
      (edges : ∀ a b, C.edge a b → relation a b)
      (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
      (parentField : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parentAddress))
      (binding : readSubscript before.heap (.reference parentAddress) (.integer (graph.label (some target))) =
        some (sourceNodeValue graph.label (some (C.jungle.parent target))))
      (actual : readSubscript before.heap (.reference parentAddress) (.integer (graph.label (some target))) = some (.integer parent))
      (nonTree : C.jungle.parent target ≠ some source)
      (rest : SourceSemanticJungleCallsDomain graph layout root events
        (sourceSemanticDeletionEdges outcome source target relation) middle after) :
      SourceSemanticJungleCallsDomain graph layout root (.deletion source target outcome :: events) relation before after

theorem sourceSemanticJungleCallsDomain_nativeScope {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {events : List (SourceSemanticCallerEvent V)} {relation : V → V → Prop} {root : V}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (matching : ∀ a b, some b ∈ successors (some a) ↔ relation a b)
    (rootLabel : graph.label (some root) = 1)
    (legal : SourceSemanticJungleCallsDomain graph layout root events relation before after) :
    ∃ current : Option V → List (Option V),
      SourceSemanticFixedVertexCallsDomain graph layout events before after ∧
      GraphInputReads after.heap graph none current ∧
      SourceSemanticCompleteCallsTrace events successors current ∧
      ∀ a b, some b ∈ current (some a) ↔ sourceSemanticCallsEdges events relation a b := by
  induction legal generalizing successors with
  | done state edges => exact ⟨successors,.done state,reads,.done successors,matching⟩
  | @insertion before middle after capture source target outcome events relation C head edges onlyRoot absent rest ih =>
    have oldEdges : ∀ a b, C.edge a b → some b ∈ successors (some a) :=
      fun a b edge => (matching a b).mpr (edges a b edge)
    have oldAbsent : some target ∉ successors (some source) :=
      fun member => absent ((matching source target).mp member)
    obtain ⟨predecessor,targetRead,sourceAbsent,targetAbsent,retained⟩ :=
      sourceCallerInsertion_semanticNativeGuards memory domain address reads oldEdges onlyRoot rootLabel oldAbsent
    have sourceRead : readSubscript before.heap (.reference layout.successors)
        (.integer (graph.label (some source))) = some (.reference (graph.cell (some source))) := by
      simpa only [address] using reads.cellRead (some source) (by simp)
    obtain ⟨current,currentReads,members⟩ := sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads
      (source := source) (target := target) memory different domain address reads targetRead sourceAbsent targetAbsent retained head
    have step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticInsertionEdges outcome source target (fun a b => some b ∈ successors (some a)) a b := by
      cases outcome with
      | returned verdict => cases verdict <;> simpa [sourceSemanticInsertionEdges] using members
      | falsePositive diagnostic => simpa [sourceSemanticInsertionEdges] using members
      | irreducibleError => simpa [sourceSemanticInsertionEdges] using members
    have nextMatching : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticInsertionEdges outcome source target relation a b := by
      simpa only [matching] using step
    obtain ⟨final,scope,finalReads,trace,finalMatching⟩ := ih
      (sourceRedSeqInsertionRun_memory memory head) (sourceRedSeqInsertionRun_graphDomain memory different domain head)
      currentReads nextMatching
    exact ⟨final,.insertion head sourceRead targetRead sourceAbsent targetAbsent retained scope,
      finalReads,.insertion step trace,by simpa [sourceSemanticCallsEdges] using finalMatching⟩
  | @deletion before middle after capture source target outcome events relation C parentAddress parent head edges onlyRoot parentField binding actual nonTree rest ih =>
    have oldEdges : ∀ a b, C.edge a b → some b ∈ successors (some a) :=
      fun a b edge => (matching a b).mpr (edges a b edge)
    have guard := sourceProtectedDeletionDomain_semantic (outcome := outcome) memory domain address reads oldEdges onlyRoot
      rootLabel parentField binding actual nonTree
    obtain ⟨current,currentReads,members⟩ := sourceRedSeqDeletionRun_protected_semanticGraphInputReads
      (source := source) (target := target) memory different domain address reads guard head
    have step : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticDeletionEdges outcome source target (fun a b => some b ∈ successors (some a)) a b := by
      cases outcome with
      | returned verdict => cases verdict <;> simpa [sourceSemanticDeletionEdges] using members
      | falsePositive nativeSource nativeTarget diagnostic => simpa [sourceSemanticDeletionEdges] using members
    have nextMatching : ∀ a b, some b ∈ current (some a) ↔
        sourceSemanticDeletionEdges outcome source target relation a b := by
      simpa only [matching] using step
    have currentState := sourceRedSeqDeletionRun_result memory different domain head
    obtain ⟨final,scope,finalReads,trace,finalMatching⟩ := ih currentState.1 currentState.2 currentReads nextMatching
    exact ⟨final,.deletion head guard scope,finalReads,.deletion step trace,
      by simpa [sourceSemanticCallsEdges] using finalMatching⟩

theorem sourceRedSeqStateRun_jungleCalls_firstFiveGraphReads {V : Type u}
    {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {events : List (SourceSemanticCallerEvent V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads initialized.heap graph none successors)
    (virtualLabel : graph.label none = 0) (rootLabel : graph.label (some root) = 1)
    (legal : SourceSemanticJungleCallsDomain graph layout root events
      (fun a b => some b ∈ successors (some a)) initialized after) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      SourceSemanticCompleteCallsTrace events successors current ∧
      (∀ a b, some b ∈ current (some a) ↔
        sourceSemanticCallsEdges events (fun a b => some b ∈ successors (some a)) a b) ∧
      ∃ childCell intervalCell : Option V → Nat,
        readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
        readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
        (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
        (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
        (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  obtain ⟨current,scope,currentReads,trace,matching⟩ := sourceSemanticJungleCallsDomain_nativeScope
    memory different domain address reads (fun _ _ => Iff.rfl) rootLabel legal
  obtain ⟨calls,nativeScope⟩ := sourceSemanticFixedVertexCallsDomain_completeCalls scope
  have fields := sourceRedSeqStateRun_fixedVertexCompleteCalls_firstFiveReads live init address reads virtualLabel nativeScope
  exact ⟨current,currentReads,trace,matching,fields⟩

theorem sourceRedSeqStateRun_initialGraphReads_subsingleton {V : Type u}
    {origin initialized : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads initialized.heap graph none successors) :
    ∀ a b : V, a = b := by
  have initial := sourceRedSeqStateRun_memory live init
  have labelOne : ∀ node : V, graph.label (some node) = 1 := by
    intro node
    by_cases same : graph.label (some node) = 1
    · exact same
    · have read : readSubscript initialized.heap (.reference layout.successors)
          (.integer (graph.label (some node))) = some (.reference (graph.cell (some node))) := by
        simpa only [address] using reads.cellRead (some node) (by simp)
      simp [readSubscript,initial.successors.dictionaryTyped,sourceCallerRootGraphEntries,same] at read
  intro a b
  exact Option.some.inj (graph.injective ((labelOne a).trans (labelOne b).symm))

end LNF.Reducible.DfsD3
