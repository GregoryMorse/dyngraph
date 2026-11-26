module

public import LNF.Reducible.SourceDfsRegistrationSnapshotHistory
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerNodeClockEffects
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Actual guarded caller registration, including repeated endpoint labels.
Graph guards derive freshness from ordinary BEFORE graph/DFS coverage. Native
six-field contents survive graph prefixes and LNF tails by existing frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def CallerRegistrationSnapshotCoverage (state : OwnedHeap) (layout : SourceRedSeqStateLayout) : Prop :=
  ∀ key : Int,
    (readSubscript state.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
      key = 0 ∨ readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none) ∧
    (readSubscript state.heap (.reference layout.intervals) (.integer key) ≠ none ↔
      key = 0 ∨ readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none) ∧
    (readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none ↔
      readSubscript state.heap (.reference layout.predecessors) (.integer key) ≠ none)

theorem sourceCallerInsertionRegisterRun_snapshotState {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ updated, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) := by
  cases run with
  | register succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have tree1 := sourceGraphCellStore_ownedTreeFrame memory.storage.core.live memory.storage.successors.owned succ
    have clock1 := sourceGraphCellStore_clockPayloadFrame memory.storage.core.live memory.storage.successors.owned succ
    have firstReads := dfsSnapshotReads_treeClockFrames memory.storage.core reads tree1 clock1
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have tree2 := sourceGraphCellStore_ownedTreeFrame first.storage.core.live first.storage.predecessors.owned pred
    have clock2 := sourceGraphCellStore_clockPayloadFrame first.storage.core.live first.storage.predecessors.owned pred
    have secondReads := dfsSnapshotReads_treeClockFrames first.storage.core firstReads tree2 clock2
    have secondRoot := (ownedTreeFrame_attribute tree2 first.storage.core.fields.owned "virtual_root").trans
      ((ownedTreeFrame_attribute tree1 memory.storage.core.fields.owned "virtual_root").trans rootRead)
    obtain ⟨updated, dfsReads, nextInvariant⟩ := sourceAddNodeDfs_registrationSnapshotState
      (callerGraphStorage_successors second.storage) secondReads invariant nonzero fresh secondRoot dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have outside := (sourceLnfMaintainedWriteHistory_result third.storage third.lnf
      (sourceLnfAddNodeRun_history third.lnf lnf)).2.2
    exact ⟨updated, dfsSnapshotReads_treeClockFrames third.storage.core dfsReads
      (sourceLnfOutsideFrame_ownedTree outside) (sourceLnfOutsideFrame_clockPayload outside), nextInvariant⟩

theorem callerRegistrationSnapshot_graphMembership {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {vertices : List Int} {data : DfsSnapshotPayload} {key : Int}
    (memory : SourceJointCallerMemory state layout)
    (reads : DfsSnapshotReads state.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (coverage : CallerRegistrationSnapshotCoverage state layout) (nonzero : key ≠ 0) :
    sourceGraphKeyContains state.heap layout.successors key = some true ↔ key ∈ vertices := by
  have native : sourceGraphKeyContains state.heap layout.successors key = some true ↔
      readSubscript state.heap (.reference layout.successors) (.integer key) ≠ none := by
    obtain ⟨entries, order, typed⟩ := memory.storage.successors.typed
    cases lookup : entries key <;> simp [sourceGraphKeyContains, readSubscript, typed, lookup]
  have childNative : readSubscript state.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
      data.children key ≠ none := by
    simpa only [readSubscript, reads.childrenData.typed] using not_congr (reads.childrenData.absent key)
  constructor
  · intro guard
    have child := (coverage key).1.mpr (Or.inr (native.mp guard))
    exact ((invariant.childDomain key).mp (childNative.mp child)).resolve_left nonzero
  · intro member
    have child := childNative.mpr ((invariant.childDomain key).mpr (Or.inr member))
    exact native.mpr (((coverage key).1.mp child).resolve_left nonzero)

theorem sourceCallerInsertionRegisterLoop_snapshotState {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (coverage : CallerRegistrationSnapshotCoverage before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (nonzero : ∀ node, node ∈ nodes → node ≠ 0)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    ∃ updated final,
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated final ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      (∀ key, key ∈ final ↔ key ∈ vertices ∨ key ∈ nodes) := by
  induction run generalizing data vertices with
  | done => exact ⟨data, vertices, reads, invariant, coverage, by simp⟩
  | @present node rest before after guard tail ih =>
    have nodeNonzero := nonzero node (by simp)
    have member := (callerRegistrationSnapshot_graphMembership memory reads invariant coverage nodeNonzero).mp guard
    obtain ⟨updated, final, nextReads, nextInvariant, nextCoverage, members⟩ :=
      ih memory reads invariant coverage rootRead (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, nextReads, nextInvariant, nextCoverage, ?_⟩
    intro key
    rw [members]
    constructor
    · intro current
      exact current.elim Or.inl (fun tailMember => Or.inr (by simp [tailMember]))
    · intro current
      rcases current with old | headOrTail
      · exact Or.inl old
      · rcases List.mem_cons.mp headOrTail with same | tailMember
        · exact Or.inl (same ▸ member)
        · exact Or.inr tailMember
  | @fresh node rest before middle after guard head tail ih =>
    have nodeNonzero := nonzero node (by simp)
    have fresh : node ∉ vertices := by
      intro member
      have present := (callerRegistrationSnapshot_graphMembership memory reads invariant coverage nodeNonzero).mpr member
      rw [present] at guard
      cases guard
    obtain ⟨nextData, nextReads, nextInvariant⟩ := sourceCallerInsertionRegisterRun_snapshotState
      memory reads invariant nodeNonzero fresh rootRead head
    have nextMemory := sourceCallerInsertionRegisterRun_memory memory head
    have nextCoverage := sourceCallerInsertionRegisterRun_keyCoverage memory different coverage head
    have nextRoot : readAttribute middle.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute, sourceCallerInsertionRegisterRun_attributeFrame memory head] using rootRead
    obtain ⟨updated, final, lastReads, lastInvariant, lastCoverage, members⟩ :=
      ih nextMemory nextReads nextInvariant nextCoverage nextRoot (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, lastReads, lastInvariant, lastCoverage, ?_⟩
    intro key
    simpa only [List.mem_cons, or_assoc, or_comm, or_left_comm] using members key

end LNF.Reducible.DfsD3
