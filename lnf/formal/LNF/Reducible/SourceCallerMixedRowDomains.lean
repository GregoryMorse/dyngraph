module

public import LNF.Reducible.SourceCallerDeletionGraphFrame
public import LNF.Reducible.SourceCallerCompleteGraphHistory
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorDictionaryTypes
import LNF.Reducible.SourceCallerConstructorRowDomains
import LNF.Reducible.SourceCallerDefaultFieldHistory
import LNF.Reducible.SourceCallerDictionaryTypeHistory

public section

/-! Mixed actual caller histories with BEFORE-only finite scope certificates.
No AFTER key coverage, memory, reads or frame is included in the certificate.
Producing these certificates from semantic legal history remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

abbrev SourceCallerFixedVertexCoverage (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop :=
∀ key : Int,
      (readSubscript state.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript state.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript state.heap (.reference layout.predecessors) (.integer key) ≠ none)

private theorem snapshotList_domain {heap : Heap} {dictionary : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order) (key : Int) :
    readSubscript heap (.reference dictionary) (.integer key) ≠ none ↔ data key ≠ none := by
  simpa only [readSubscript,view.typed] using not_congr (view.absent key)

private theorem snapshot_sameDomains {before after : Heap} {tree children intervals reverse : Nat}
    {data : DfsSnapshotPayload}
    (old : DfsSnapshotReads before tree children intervals reverse data)
    (current : DfsSnapshotReads after tree children intervals reverse data) :
    ∀ key : Int,
      (readSubscript after (.reference children) (.integer key) ≠ none ↔
        readSubscript before (.reference children) (.integer key) ≠ none) ∧
      (readSubscript after (.reference intervals) (.integer key) ≠ none ↔
        readSubscript before (.reference intervals) (.integer key) ≠ none) := by
  intro key
  exact ⟨(snapshotList_domain current.childrenData key).trans (snapshotList_domain old.childrenData key).symm,
    (snapshotList_domain current.intervalData key).trans (snapshotList_domain old.intervalData key).symm⟩


@[expose] def SourceProtectedDeletionDomain (before : OwnedHeap) (layout : SourceRedSeqStateLayout)
    (root source target : Int) (outcome : SourceRedSeqDeletionOutcome) : Prop :=
  outcome = .returned true → ∃ parent dictionary,
    SourceCallerGraphRowsUnique before layout ∧
    readAttribute before.heap (.reference layout.dfs.tree) "pred" = some dictionary ∧
    readSubscript before.heap dictionary (.integer target) = some (.integer parent) ∧
    parent ≠ source ∧
    ∀ node ∈ [source,target], node = root ∨ ∃ dictionary cell neighbor,
      ((dictionary = layout.successors ∧ (node ≠ source ∨ neighbor ≠ target)) ∨
       (dictionary = layout.predecessors ∧ (node ≠ target ∨ neighbor ≠ source))) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor

theorem sourceRedSeqDeletionRun_protected_keyCoverageGraphFrame
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (coverage : SourceCallerFixedVertexCoverage before layout)
    (scope : SourceProtectedDeletionDomain before layout root source target outcome)
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome) :
    SourceCallerFixedVertexCoverage after layout ∧
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  cases run with
  | accepted childField reads remove binder cleanup =>
    obtain ⟨parent,dictionary,unique,parentField,parentRead,nonTree,retained⟩ := scope rfl
    have result := sourceRedSeqDeletionRun_nonTree_protectedCleanup_rowDomainGraphFrame
      memory unique childField reads parentField parentRead nonTree coverage retained remove binder cleanup
    exact ⟨result.2,result.1⟩
  | caught reads remove binder reinsert crosscheck =>
    have result := sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck
    have rows := snapshot_sameDomains reads result.1
    have successors := result.2.2.1
    have predecessors := result.2.2.2.1
    refine ⟨?_,successors,predecessors⟩
    intro key
    have s : readSubscript after.heap (.reference layout.successors) (.integer key) =
        readSubscript before.heap (.reference layout.successors) (.integer key) := by
      simp only [readSubscript,successors]
    have p : readSubscript after.heap (.reference layout.predecessors) (.integer key) =
        readSubscript before.heap (.reference layout.predecessors) (.integer key) := by
      simp only [readSubscript,predecessors]
    rw [s,p]
    exact ⟨(rows key).1.trans (coverage key).1,
      (rows key).2.trans (coverage key).2.1,(coverage key).2.2⟩

inductive SourceFixedVertexCompleteCallsDomain (layout : SourceRedSeqStateLayout) :
    {before after : OwnedHeap} → SourceRedSeqCompleteCallsHistory layout before after → Prop where
  | done (state : OwnedHeap) : SourceFixedVertexCompleteCallsDomain layout (.done state)
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : Int} {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
      {head : SourceRedSeqInsertionRun layout capture source target before middle outcome}
      {tail : SourceRedSeqCompleteCallsHistory layout middle after}
      (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
      (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
      (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
      (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
      (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
        (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor)
      (rest : SourceFixedVertexCompleteCallsDomain layout tail) :
      SourceFixedVertexCompleteCallsDomain layout (.insertion head tail)
  | deletion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : Int} {outcome : SourceRedSeqDeletionOutcome}
      {head : SourceRedSeqDeletionRun layout capture 1 source target before middle outcome}
      {tail : SourceRedSeqCompleteCallsHistory layout middle after}
      (scope : SourceProtectedDeletionDomain before layout 1 source target outcome)
      (rest : SourceFixedVertexCompleteCallsDomain layout tail) :
      SourceFixedVertexCompleteCallsDomain layout (.deletion head tail)

theorem sourceRedSeqCompleteCallsHistory_fixedVertex_keyCoverageGraphFrame
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {calls : SourceRedSeqCompleteCallsHistory layout before after}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (coverage : SourceCallerFixedVertexCoverage before layout)
    (legal : SourceFixedVertexCompleteCallsDomain layout calls) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout ∧
    SourceCallerFixedVertexCoverage after layout ∧
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  induction legal with
  | done => exact ⟨memory,domain,coverage,rfl,rfl⟩
  | @insertion before middle after capture source target successor predecessor outcome head tail sourceRead targetRead sourceAbsent targetAbsent retained rest ih =>
    have first := sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained head
    have current := sourceRedSeqInsertionRun_fixedVertex_keyCoverage memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained head
    have last := ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_graphDomain memory different domain head) current
    exact ⟨last.1,last.2.1,last.2.2.1,
      last.2.2.2.1.trans first.1,last.2.2.2.2.trans first.2⟩
  | @deletion before middle after capture source target outcome head tail scope rest ih =>
    have first := sourceRedSeqDeletionRun_protected_keyCoverageGraphFrame memory coverage scope head
    have current := sourceRedSeqDeletionRun_result memory different domain head
    have last := ih current.1 current.2 first.1
    exact ⟨last.1,last.2.1,last.2.2.1,
      last.2.2.2.1.trans first.2.1,last.2.2.2.2.trans first.2.2⟩

universe u

theorem sourceRedSeqCompleteCallsHistory_fixedVertex_semanticRowReferences {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {calls : SourceRedSeqCompleteCallsHistory layout before after}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (virtualLabel : graph.label none = 0)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (legal : SourceFixedVertexCompleteCallsDomain layout calls) :
    ∀ node : Option V, ∃ child interval,
      readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference child) ∧
      readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference interval) ∧
      after.owners child = some (.childList (graph.label node)) ∧
      after.owners interval = some (.intervalList (graph.label node)) := by
  obtain ⟨current,currentDomain,currentCoverage,dictionaries⟩ :=
    sourceRedSeqCompleteCallsHistory_fixedVertex_keyCoverageGraphFrame memory different domain coverage legal
  intro node
  have nativePresent : graph.label node = 0 ∨
      readSubscript after.heap (.reference layout.successors) (.integer (graph.label node)) ≠ none := by
    cases node with
    | none => exact Or.inl virtualLabel
    | some node =>
      right
      have read : readSubscript after.heap (.reference layout.successors) (.integer (graph.label (some node))) =
          some (.reference (graph.cell (some node))) := by
        simpa only [readSubscript,dictionaries.1,address] using graphReads.cellRead (some node) (by simp)
      simp [read]
  have childPresent := (currentCoverage (graph.label node)).1.mpr nativePresent
  have intervalPresent := (currentCoverage (graph.label node)).2.1.mpr nativePresent
  cases childRead : readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) with
  | none => exact False.elim (childPresent childRead)
  | some value =>
    obtain ⟨child,values,same,childOwned,childTyped⟩ := current.storage.core.children.cells _ _ childRead
    obtain ⟨clock⟩ := current.storage.core.clock
    cases intervalRead : readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) with
    | none => exact False.elim (intervalPresent intervalRead)
    | some intervalValue =>
      obtain ⟨interval,intervalSame,intervalOwned⟩ := clock.cellsOwned _ _ intervalRead
      exact ⟨child,interval,by simpa only [same] using childRead,
        by simpa only [intervalSame] using intervalRead,childOwned,intervalOwned⟩

theorem sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {parent : Nat}
    {calls : SourceRedSeqCompleteCallsHistory layout before after}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (parentField : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parent))
    (parentTyped : ∃ entries order, before.heap parent = some (.dictionary entries order))
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (virtualLabel : graph.label none = 0)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (legal : SourceFixedVertexCompleteCallsDomain layout calls) :
    ∃ childCell intervalCell : Option V → Nat,
      readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parent) ∧
      (∃ entries order, after.heap parent = some (.dictionary entries order)) ∧
      (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
      (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  classical
  have rows := sourceRedSeqCompleteCallsHistory_fixedVertex_semanticRowReferences memory different domain address graphReads virtualLabel coverage legal
  let childCell : Option V → Nat := fun node => Classical.choose (rows node)
  let intervalCell : Option V → Nat := fun node => Classical.choose (Classical.choose_spec (rows node))
  have cells := fun node => Classical.choose_spec (Classical.choose_spec (rows node))
  have frame := sourceRedSeqCompleteCallsHistory_attributeFrame memory different domain calls
  have child : readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
    simpa only [readAttribute,frame] using childField
  have parentField' : readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parent) := by
    simpa only [readAttribute,frame] using parentField
  have parentType := sourceRedSeqCompleteCallsHistory_dictionaryType memory different domain parentTyped calls
  exact ⟨childCell,intervalCell,child,parentField',parentType,
    fun node => (cells node).1,fun node => (cells node).2.1⟩


theorem sourceRedSeqStateRun_fixedVertexCompleteCalls_firstFiveReads {V : Type u}
    {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {calls : SourceRedSeqCompleteCallsHistory layout initialized after}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (address : graph.dictionary = layout.successors)
    (graphReads : GraphInputReads initialized.heap graph none successors)
    (virtualLabel : graph.label none = 0)
    (legal : SourceFixedVertexCompleteCallsDomain layout calls) :
    ∃ childCell intervalCell : Option V → Nat,
      readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
      (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
      (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
      (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have fields := sourceCallerDefaultFields_ofAttributes typed
  have parentType := (sourceRedSeqStateRun_dictionaryTypes live init).1
  have coverage := sourceRedSeqStateRun_keyCoverage live init
  exact sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads memory different domain
    fields.2.1 fields.2.2.1 parentType address graphReads virtualLabel coverage legal

end LNF.Reducible.DfsD3
