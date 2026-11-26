module

public import LNF.Reducible.SourceCallerCompleteKeyCoverage
import LNF.Reducible.SourceCallerCompleteAttributeFrames
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceCallerWholeDictionaryTypes

public section

/-! Actual fixed-vertex graph dictionary frames, including rejecting cleanup.
Graph SET contents may change, and snapshot row addresses may change. Ordinary
BEFORE native conditions drive the actual control; no AFTER frame premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem graphFrame_dictionaries {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (frame : GraphPayloadFrame before after) :
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  exact ⟨(frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1,
    (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1⟩

private theorem edge_dictionaries {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {method : NativeGraphSetMethod} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) :
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  obtain ⟨se,so,st⟩ := memory.storage.successors.typed
  obtain ⟨pe,po,pt⟩ := memory.storage.predecessors.typed
  exact ⟨sourceCallerEdgeRun_dictionaryFrame st run,sourceCallerEdgeRun_dictionaryFrame pt run⟩

theorem sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame {before after : OwnedHeap}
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
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  have sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none := by
    simp [sourceRead]
  have targetPredPresent : readSubscript before.heap (.reference layout.predecessors) (.integer target) ≠ none := by
    simp [targetRead]
  have targetPresent := (coverage target).2.2.mpr targetPredPresent
  have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact sourcePresent
    · exact targetPresent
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
    have entry := edge_dictionaries memory insert
    have rollbackFrame := sourceRedSeqInsertionRollbackRun_graphDictionaries insertedMemory rollback
    exact ⟨rollbackFrame.1.trans entry.1,rollbackFrame.2.trans entry.2⟩
  | accepted register insert reads probe applyOperands apply =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    have frame := graphFrame_dictionaries insertedMemory
      (graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2))
    have entry := edge_dictionaries memory insert
    exact ⟨frame.1.trans entry.1,frame.2.trans entry.2⟩
  | applyError register insert reads probe applyOperands apply =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have probed := sourceRedSeqInsertionProbeRun_result insertedMemory reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
    have frame := graphFrame_dictionaries insertedMemory
      (graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2))
    have entry := edge_dictionaries memory insert
    exact ⟨frame.1.trans entry.1,frame.2.trans entry.2⟩
  | falsePositive register insert reads probe restore crosscheck =>
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    have insertedMemory := sourceJointCallerMemory_edge memory insert
    have restored := sourceRedSeqInsertionProbeRestore_data insertedMemory reads probe restore
    have checked := sourceCrosscheckInsertionRun_data restored.1.storage restored.2.1 crosscheck
    have frame := graphFrame_dictionaries insertedMemory
      (graphPayloadFrame_trans restored.2.2.2.1 checked.2.2.1)
    have entry := edge_dictionaries memory insert
    exact ⟨frame.1.trans entry.1,frame.2.trans entry.2⟩

theorem sourceRedSeqInsertionCallsHistory_fixedVertex_graphDictionaryFrame {before after : OwnedHeap}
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
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  induction legal with
  | done => exact ⟨rfl,rfl⟩
  | @step before middle after capture source target successor predecessor outcome head tail sourceRead targetRead sourceAbsent targetAbsent retained rest ih =>
    have first := sourceRedSeqInsertionRun_fixedVertex_graphDictionaryFrame memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained head
    have current := sourceRedSeqInsertionRun_fixedVertex_keyCoverage memory sourceRead targetRead
      sourceAbsent targetAbsent coverage retained head
    have last := ih (sourceRedSeqInsertionRun_memory memory head) current
    exact ⟨last.1.trans first.1,last.2.trans first.2⟩

universe u

theorem sourceRedSeqInsertionCallsHistory_fixedVertex_semanticRowReferences {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {calls : SourceRedSeqInsertionCallsHistory layout before after}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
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
    (legal : SourceFixedVertexInsertionCallsDomain layout calls) :
    ∀ node : Option V, ∃ child interval,
      readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference child) ∧
      readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference interval) ∧
      after.owners child = some (.childList (graph.label node)) ∧
      after.owners interval = some (.intervalList (graph.label node)) := by
  obtain ⟨current,currentCoverage⟩ := sourceRedSeqInsertionCallsHistory_fixedVertex_keyCoverage memory coverage legal
  have dictionaries := sourceRedSeqInsertionCallsHistory_fixedVertex_graphDictionaryFrame memory coverage legal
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

private theorem insertionHistory_fields {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {parent : Nat}
    (memory : SourceJointCallerMemory before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (parentField : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parent))
    (parentTyped : ∃ entries order, before.heap parent = some (.dictionary entries order))
    (calls : SourceRedSeqInsertionCallsHistory layout before after) :
    readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
    readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parent) ∧
    (∃ entries order, after.heap parent = some (.dictionary entries order)) := by
  induction calls with
  | done => exact ⟨childField,parentField,parentTyped⟩
  | step head tail ih =>
    have tree := sourceRedSeqInsertionRun_attributeFrame memory head
    exact ih (sourceRedSeqInsertionRun_memory memory head)
      (by simpa only [readAttribute,tree] using childField)
      (by simpa only [readAttribute,tree] using parentField)
      (sourceRedSeqInsertionRun_dictionaryType memory parentTyped head)

theorem sourceRedSeqInsertionCallsHistory_fixedVertex_firstFiveReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {parent : Nat}
    {calls : SourceRedSeqInsertionCallsHistory layout before after}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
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
    (legal : SourceFixedVertexInsertionCallsDomain layout calls) :
    ∃ childCell intervalCell : Option V → Nat,
      readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parent) ∧
      (∃ entries order, after.heap parent = some (.dictionary entries order)) ∧
      (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
      (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  classical
  have rows := sourceRedSeqInsertionCallsHistory_fixedVertex_semanticRowReferences memory address graphReads virtualLabel coverage legal
  let childCell : Option V → Nat := fun node => Classical.choose (rows node)
  let intervalCell : Option V → Nat := fun node => Classical.choose (Classical.choose_spec (rows node))
  have cells := fun node => Classical.choose_spec (Classical.choose_spec (rows node))
  obtain ⟨child,parentField,parentType⟩ := insertionHistory_fields memory childField parentField parentTyped calls
  exact ⟨childCell,intervalCell,child,parentField,parentType,
    fun node => (cells node).1,fun node => (cells node).2.1⟩

end LNF.Reducible.DfsD3
