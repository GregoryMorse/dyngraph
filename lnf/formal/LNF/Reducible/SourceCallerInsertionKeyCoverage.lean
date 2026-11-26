module

public import LNF.Reducible.SourceCallerInsertionRegistryFrame
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Native-key coverage through actual insertion probe and fixed-vertex accepted
caller branches. Coverage is a BEFORE induction invariant, never an AFTER input.
Probe and apply callback executions are independent. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem coverage_transport {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (children : after.heap layout.dfs.successors = before.heap layout.dfs.successors)
    (intervals : after.heap layout.intervals = before.heap layout.intervals)
    (successors : after.heap layout.successors = before.heap layout.successors)
    (predecessors : after.heap layout.predecessors = before.heap layout.predecessors)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none)) : ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  intro key
  simpa only [readSubscript,children,intervals,successors,predecessors] using coverage key

theorem sourceRedSeqInsertionProbeRun_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have registry := sourceRedSeqInsertionProbeRun_registryDictionaryFrame memory run
  have graph := (sourceRedSeqInsertionProbeRun_result memory reads run).2.2.2.1
  have succFrame := (graph _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (graph _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact coverage_transport registry.1 registry.2 succFrame predFrame coverage

private theorem apply_graphFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (frame : SourceLnfOutsideFrame before after) :
    after.heap layout.successors = before.heap layout.successors ∧
    after.heap layout.predecessors = before.heap layout.predecessors := by
  exact ⟨(frame _ _ memory.storage.successors.owned (by simp [SourceLnfOutsideRegion,graphDictionaryRole])).1,
    (frame _ _ memory.storage.predecessors.owned (by simp [SourceLnfOutsideRegion,graphDictionaryRole])).1⟩

theorem sourceRedSeqInsertionRun_fixedVertex_acceptedKeyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {outcome : SourceRedSeqInsertionOutcome}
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
    (branch : outcome = .returned true ∨ outcome = .irreducibleError) : ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have registry := sourceRedSeqInsertionRun_fixedVertex_acceptedRegistryFrame memory sourcePresent targetPresent run branch
  cases run with
  | rejected register insert rollback cleanup => cases branch with
    | inl same => cases same
    | inr same => cases same
  | accepted register insert reads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    have graph := apply_graphFrame probed (sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply).2.2
    -- Use whole-call registry equality against BEFORE coverage, and compose graph-only entry/probe/apply frames.
    have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
      intro node member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact sourcePresent
      · exact targetPresent
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    obtain ⟨se,so,st⟩ := memory.storage.successors.typed
    obtain ⟨pe,po,pt⟩ := memory.storage.predecessors.typed
    have entrySucc := sourceCallerEdgeRun_nonSetFrame insert _ _ st trivial
    have entryPred := sourceCallerEdgeRun_nonSetFrame insert _ _ pt trivial
    have probeGraph := (sourceRedSeqInsertionProbeRun_result inserted reads probe).2.2.2.1
    have probeSucc := (probeGraph _ _ inserted.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    have probePred := (probeGraph _ _ inserted.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    exact coverage_transport registry.1 registry.2 (graph.1.trans (probeSucc.trans entrySucc)) (graph.2.trans (probePred.trans entryPred)) coverage
  | applyError register insert reads probe applyOperands apply =>
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    have graph := apply_graphFrame probed (sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply).2.2
    have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
      intro node member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact sourcePresent
      · exact targetPresent
    have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
    subst_vars
    obtain ⟨se,so,st⟩ := memory.storage.successors.typed
    obtain ⟨pe,po,pt⟩ := memory.storage.predecessors.typed
    have entrySucc := sourceCallerEdgeRun_nonSetFrame insert _ _ st trivial
    have entryPred := sourceCallerEdgeRun_nonSetFrame insert _ _ pt trivial
    have probeGraph := (sourceRedSeqInsertionProbeRun_result inserted reads probe).2.2.2.1
    have probeSucc := (probeGraph _ _ inserted.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    have probePred := (probeGraph _ _ inserted.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    exact coverage_transport registry.1 registry.2 (graph.1.trans (probeSucc.trans entrySucc)) (graph.2.trans (probePred.trans entryPred)) coverage
  | falsePositive register insert reads probe restore crosscheck => cases branch with
    | inl same => cases same
    | inr same => cases same
end LNF.Reducible.DfsD3
