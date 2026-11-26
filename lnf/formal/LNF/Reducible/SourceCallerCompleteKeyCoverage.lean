module

public import LNF.Reducible.SourceCallerRejectedKeyCoverage
import LNF.Reducible.SourceCallerConstructorRowDomains
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Diagnostic and all-outcome fixed-vertex insertion coverage. Actual restore
and diagnostic reads retain row domains, not row addresses. Chronological
scope certificates below supply ordinary BEFORE native edge conditions only. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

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
  have childOld : readSubscript before (.reference children) (.integer key) ≠ none ↔ data.children key ≠ none := by
    simpa only [readSubscript,old.childrenData.typed] using not_congr (old.childrenData.absent key)
  have childCurrent : readSubscript after (.reference children) (.integer key) ≠ none ↔ data.children key ≠ none := by
    simpa only [readSubscript,current.childrenData.typed] using not_congr (current.childrenData.absent key)
  have intervalOld : readSubscript before (.reference intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none := by
    simpa only [readSubscript,old.intervalData.typed] using not_congr (old.intervalData.absent key)
  have intervalCurrent : readSubscript after (.reference intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none := by
    simpa only [readSubscript,current.intervalData.typed] using not_congr (current.intervalData.absent key)
  exact ⟨childCurrent.trans childOld.symm,intervalCurrent.trans intervalOld.symm⟩

theorem sourceRedSeqInsertionRun_fixedVertex_falsePositiveKeyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {outcome : SourceRedSeqInsertionOutcome} {diagnostic : Nat}
    (memory : SourceJointCallerMemory before layout)
    (sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none)
    (targetPresent : readSubscript before.heap (.reference layout.successors) (.integer target) ≠ none)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome)
    (branch : outcome = .falsePositive diagnostic) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  cases run with
  | rejected register insert rollback cleanup => cases branch
  | accepted register insert reads probe applyOperands apply => cases branch
  | applyError register insert reads probe applyOperands apply => cases branch
  | falsePositive register insert reads probe restore crosscheck =>
    have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
      intro node member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact sourcePresent
      · exact targetPresent
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have insertedCoverage := sourceCallerEdgeRun_keyCoverage memory coverage insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    have rows := snapshot_sameDomains reads checked.1
    have graph := graphPayloadFrame_trans restored.2.2.2.1 checked.2.2.1
    have successors := (graph _ _ insertedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    have predecessors := (graph _ _ insertedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    intro key
    have current := insertedCoverage key
    rw [← (rows key).1,← (rows key).2] at current
    simpa only [readSubscript,successors,predecessors] using current

theorem sourceRedSeqInsertionRun_fixedVertex_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
    (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
    (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  cases outcome with
  | returned accepted =>
    exact sourceRedSeqInsertionRun_fixedVertex_normalKeyCoverage memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained run (Or.inl ⟨accepted,rfl⟩)
  | irreducibleError =>
    exact sourceRedSeqInsertionRun_fixedVertex_normalKeyCoverage memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained run (Or.inr rfl)
  | falsePositive diagnostic =>
    have sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none := by
      simp [sourceRead]
    have targetPredPresent : readSubscript before.heap (.reference layout.predecessors) (.integer target) ≠ none := by
      simp [targetRead]
    exact sourceRedSeqInsertionRun_fixedVertex_falsePositiveKeyCoverage memory sourcePresent
      ((coverage target).2.2.mpr targetPredPresent) coverage run rfl

universe u

theorem sourceRedSeqInsertionRun_semantic_keyCoverage {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {outcome : SourceRedSeqInsertionOutcome}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (sourceAbsent : nativeIntSetContains before.heap (.reference (graph.cell (some source)))
      (graph.label (some target)) = some false)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceRedSeqInsertionRun layout capture (graph.label (some source)) (graph.label (some target)) before after outcome) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have sourceRead : readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some source))) =
      some (.reference (graph.cell (some source))) := by
    simpa only [address] using reads.cellRead (some source) (by simp)
  have targetSucc : readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some target))) =
      some (.reference (graph.cell (some target))) := by
    simpa only [address] using reads.cellRead (some target) (by simp)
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
  have retained : ∀ node ∈ [graph.label (some source),graph.label (some target)], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact incident source
    · exact incident target
  exact sourceRedSeqInsertionRun_fixedVertex_keyCoverage memory sourceRead targetRead
    sourceAbsent targetAbsent coverage retained run

/- Scope of the actual call history: these are BEFORE native conditions,
   never a coverage or AFTER certificate. This does not assert the Python
   driver catches exceptions and continues after diagnostics. -/
inductive SourceFixedVertexInsertionCallsDomain (layout : SourceRedSeqStateLayout) :
    {before after : OwnedHeap} → SourceRedSeqInsertionCallsHistory layout before after → Prop where
  | done (state : OwnedHeap) : SourceFixedVertexInsertionCallsDomain layout (.done state)
  | step {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int}
      {successor predecessor : Nat} {outcome : SourceRedSeqInsertionOutcome}
      {head : SourceRedSeqInsertionRun layout capture source target before middle outcome}
      {tail : SourceRedSeqInsertionCallsHistory layout middle after}
      (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference successor))
      (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference predecessor))
      (sourceAbsent : nativeIntSetContains before.heap (.reference successor) target = some false)
      (targetAbsent : nativeIntSetContains before.heap (.reference predecessor) source = some false)
      (retained : ∀ node ∈ [source,target], node = 1 ∨ ∃ dictionary cell neighbor,
        (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor)
      (rest : SourceFixedVertexInsertionCallsDomain layout tail) :
      SourceFixedVertexInsertionCallsDomain layout (.step head tail)

theorem sourceRedSeqInsertionCallsHistory_fixedVertex_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {calls : SourceRedSeqInsertionCallsHistory layout before after}
    (memory : SourceJointCallerMemory before layout)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (legal : SourceFixedVertexInsertionCallsDomain layout calls) :
    SourceJointCallerMemory after layout ∧ (
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none)) := by
  induction legal with
  | done => exact ⟨memory,coverage⟩
  | @step before middle after capture source target successor predecessor outcome head tail sourceRead targetRead sourceAbsent targetAbsent retained rest ih =>
    exact ih (sourceRedSeqInsertionRun_memory memory head)
      (sourceRedSeqInsertionRun_fixedVertex_keyCoverage memory sourceRead targetRead
        sourceAbsent targetAbsent coverage retained head)

theorem sourceRedSeqStateRun_fixedVertexInsertionCalls_keyCoverage {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    {calls : SourceRedSeqInsertionCallsHistory layout initialized after}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (legal : SourceFixedVertexInsertionCallsDomain layout calls) :
    SourceJointCallerMemory after layout ∧ (
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none)) := by
  exact sourceRedSeqInsertionCallsHistory_fixedVertex_keyCoverage
    (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init))
    (sourceRedSeqStateRun_keyCoverage live init) legal

end LNF.Reducible.DfsD3
