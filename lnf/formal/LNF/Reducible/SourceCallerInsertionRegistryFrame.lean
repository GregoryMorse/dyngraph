module

public import LNF.Reducible.SourceDfsSuffixDictionaryFrame
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Concrete caller binding and whole accepted insertion dictionary frames.
Existing endpoint reads are BEFORE fixed-vertex conditions. Actual probe and
apply executions remain independent; no verdict/effect equality is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionDfsRun_registryDictionaryFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    after.heap children = before.heap children ∧ after.heap intervals = before.heap intervals := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    simpa only [childAddress,intervalAddress] using
      sourceInsertionLiteral_registryDictionaryFrame shaped graphReads reads parents pre post actual

private theorem registryOwners {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory state layout) :
    state.owners layout.dfs.successors = some .childDictionary ∧
    state.owners layout.intervals = some .intervalDictionary := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := memory.storage.core.children.dictionary
  have same := Value.reference.inj reference
  obtain ⟨clock⟩ := memory.storage.core.clock
  have interval := Value.reference.inj clock.intervalReference
  exact ⟨by simpa only [← same] using owned,by simpa only [← interval] using clock.intervalOwned⟩

private theorem registryTypes {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory state layout) :
    (∃ entries order, state.heap layout.dfs.successors = some (.dictionary entries order)) ∧
    (∃ entries order, state.heap layout.intervals = some (.dictionary entries order)) := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := memory.storage.core.children.dictionary
  have same := Value.reference.inj reference
  obtain ⟨clock⟩ := memory.storage.core.clock
  have interval := Value.reference.inj clock.intervalReference
  exact ⟨⟨entries,order,by simpa only [← same] using typed⟩,
    ⟨clock.intervalEntries,clock.intervalOrder,by simpa only [← interval] using clock.intervalHeap⟩⟩

private theorem outside_registryFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (frame : SourceLnfOutsideFrame before after) :
    after.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    after.heap layout.intervals = before.heap layout.intervals := by
  have owners := registryOwners memory
  exact ⟨(frame _ _ owners.1 (by simp [SourceLnfOutsideRegion])).1,
    (frame _ _ owners.2 (by simp [SourceLnfOutsideRegion])).1⟩

theorem sourceRedSeqInsertionProbeRun_registryDictionaryFrame {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {snapshot : DfsRestoreInputs} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted) :
    after.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    after.heap layout.intervals = before.heap layout.intervals := by
  cases run with
  | probe save dfsOperands dfs lnfOperands callback =>
    have types := registryTypes memory
    obtain ⟨childEntries,childOrder,childTyped⟩ := types.1
    obtain ⟨intervalEntries,intervalOrder,intervalTyped⟩ := types.2
    have childFirst := sourceDfsSnapshot_existingFrame save _ _ childTyped
    have intervalFirst := sourceDfsSnapshot_existingFrame save _ _ intervalTyped
    have captured := sourceJointCallerMemory_snapshot memory save
    have second := sourceCallerInsertionDfsRun_registryDictionaryFrame captured.storage dfs
    have dfser := sourceJointCallerMemory_insertionDfs captured dfs
    have allCallback := sourceLnfInsertionCallbackProbe_ownedFrame dfser.storage dfser.lnf callback
    have owners := registryOwners dfser
    have thirdChild := (allCallback _ _ owners.1 trivial).1
    have thirdInterval := (allCallback _ _ owners.2 trivial).1
    exact ⟨thirdChild.trans (second.1.trans childFirst),thirdInterval.trans (second.2.trans intervalFirst)⟩

private theorem entry_registryFrame {before registered inserted : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none)
    (targetPresent : readSubscript before.heap (.reference layout.successors) (.integer target) ≠ none)
    (register : SourceCallerInsertionRegisterLoop layout [source,target] before registered)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted) :
    inserted.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    inserted.heap layout.intervals = before.heap layout.intervals := by
  have present : ∀ node ∈ [source,target], readSubscript before.heap (.reference layout.successors) (.integer node) ≠ none := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact sourcePresent
    · exact targetPresent
  have same := sourceCallerInsertionRegisterLoop_existingKeys memory present register
  subst registered
  have types := registryTypes memory
  obtain ⟨ce,co,ct⟩ := types.1
  obtain ⟨ie,io,it⟩ := types.2
  exact ⟨sourceCallerEdgeRun_nonSetFrame insert _ _ ct trivial,
    sourceCallerEdgeRun_nonSetFrame insert _ _ it trivial⟩

theorem sourceRedSeqInsertionRun_fixedVertex_acceptedRegistryFrame {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (sourcePresent : readSubscript before.heap (.reference layout.successors) (.integer source) ≠ none)
    (targetPresent : readSubscript before.heap (.reference layout.successors) (.integer target) ≠ none)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome)
    (branch : outcome = .returned true ∨ outcome = .irreducibleError) :
    after.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    after.heap layout.intervals = before.heap layout.intervals := by
  cases run with
  | rejected register insert rollback cleanup => cases branch with
    | inl same => cases same
    | inr same => cases same
  | accepted register insert reads probe applyOperands apply =>
    have first := entry_registryFrame memory sourcePresent targetPresent register insert
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have second := sourceRedSeqInsertionProbeRun_registryDictionaryFrame inserted probe
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    have third := outside_registryFrame probed (sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply).2.2
    exact ⟨third.1.trans (second.1.trans first.1),third.2.trans (second.2.trans first.2)⟩
  | applyError register insert reads probe applyOperands apply =>
    have first := entry_registryFrame memory sourcePresent targetPresent register insert
    have registered := sourceCallerInsertionRegisterLoop_memory memory register
    have inserted := sourceJointCallerMemory_edge registered insert
    have second := sourceRedSeqInsertionProbeRun_registryDictionaryFrame inserted probe
    have probed := (sourceRedSeqInsertionProbeRun_result inserted reads probe).1
    have third := outside_registryFrame probed (sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply).2.2
    exact ⟨third.1.trans (second.1.trans first.1),third.2.trans (second.2.trans first.2)⟩
  | falsePositive register insert reads probe restore crosscheck => cases branch with
    | inl same => cases same
    | inr same => cases same
end LNF.Reducible.DfsD3
