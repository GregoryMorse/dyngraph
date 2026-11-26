module

public import LNF.Reducible.SourceCallerConstructorSnapshot
import LNF.Reducible.SourceTreeNodeConsistency
import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorRowDomains
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerRootSnapshotReads
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Native consistency and unique child rows derive from actual construction and
its guarded registration history. This is not semantic Jungle or clock validity. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem initialDfsSnapshot_snapshotConsistency :
    SnapshotChildParentConsistency initialDfsSnapshotPayload.children initialDfsSnapshotPayload.parents ∧
      SnapshotUniqueChildLists initialDfsSnapshotPayload.children := by
  constructor
  · intro source values row target member
    by_cases zero : source = 0
    · have empty : values = [] := by simpa [initialDfsSnapshotPayload,zero] using row.symm
      subst values
      cases member
    · simp [initialDfsSnapshotPayload,zero] at row
  · intro source values row
    by_cases zero : source = 0
    · have empty : values = [] := by simpa [initialDfsSnapshotPayload,zero] using row.symm
      subst values
      simp
    · simp [initialDfsSnapshotPayload,zero] at row

theorem sourceCallerAddNodeDfs_registrationSnapshotConsistency {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children := by
  have childAbsent : data.children node = none := by
    by_cases absent : data.children node = none
    · exact absent
    · exact False.elim (((invariant.childDomain node).mp absent).elim nonzero fresh)
  have parentAbsent : data.parents node = none := by
    by_cases absent : data.parents node = none
    · exact absent
    · exact False.elim (((invariant.parentDomain node).mp absent).elim nonzero fresh)
  have intervalAbsent : data.intervals node = none := by
    by_cases absent : data.intervals node = none
    · exact absent
    · exact False.elim (((invariant.intervalDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues, ending, childRoot, intervalRoot, reverseEnd, reverseAbove⟩ := invariant.frontier
  have step := sourceCallerAddNodeDfs_snapshotReads storage reads rootRead invariant.levelNone
    invariant.childSound invariant.intervalSound childAbsent parentAbsent intervalAbsent childRoot intervalRoot
    reverseEnd (reverseAbove (ending + 1) (by omega)) (reverseAbove (ending + 2) (by omega)) run
  refine ⟨registeredDfsSnapshotPayload data node 0 1 ending rootValues, step.1, ?_, ?_, ?_⟩
  · refine ⟨rfl, step.2.1, step.2.2, ?_, ?_, ?_, ?_⟩
    · intro key
      by_cases zero : key = 0
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero]
      · by_cases same : key = node
        · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero]
        · simpa [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero] using invariant.childDomain key
    · intro key
      by_cases same : key = node
      · simp [registeredDfsSnapshotPayload, same]
      · simpa [registeredDfsSnapshotPayload, same] using invariant.parentDomain key
    · intro key
      by_cases zero : key = 0
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero]
      · by_cases same : key = node
        · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero]
        · simpa [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero] using invariant.intervalDomain key
    · refine ⟨rootValues ++ [.integer node], ending + 2, ?_, ?_, ?_, ?_⟩
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet]
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet]
      · simp [registeredDfsSnapshotPayload]
      · intro key greater
        have last : key ≠ ending + 2 := by omega
        have next : key ≠ ending + 1 := by omega
        have old : key ≠ ending := by omega
        simp [registeredDfsSnapshotPayload, last, next, old, reverseAbove key (by omega)]
  · exact snapshotChildParentConsistency_freshNode consistent parentAbsent childAbsent childRoot
  · exact snapshotUniqueChildLists_freshNode consistent unique parentAbsent childAbsent childRoot

theorem sourceCallerInitDfsRootRun_snapshotConsistency {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationSnapshotConsistency core initial.1
      initialDfsSnapshot_registrationInvariant initialDfsSnapshot_snapshotConsistency.1
      initialDfsSnapshot_snapshotConsistency.2 nonzero (by simp) initial.2 addRoot


theorem sourceCallerInsertionRegisterRun_snapshotConsistency {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ updated, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children := by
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
    obtain ⟨updated, dfsReads, nextInvariant, nextConsistent, nextUnique⟩ := sourceCallerAddNodeDfs_registrationSnapshotConsistency
      second.storage.core secondReads invariant consistent unique nonzero fresh secondRoot dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have outside := (sourceLnfMaintainedWriteHistory_result third.storage third.lnf
      (sourceLnfAddNodeRun_history third.lnf lnf)).2.2
    exact ⟨updated, dfsSnapshotReads_treeClockFrames third.storage.core dfsReads
      (sourceLnfOutsideFrame_ownedTree outside) (sourceLnfOutsideFrame_clockPayload outside), nextInvariant, nextConsistent, nextUnique⟩

theorem sourceCallerInsertionRegisterLoop_snapshotConsistency {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (coverage : CallerRegistrationSnapshotCoverage before layout)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (nonzero : ∀ node, node ∈ nodes → node ≠ 0)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    ∃ updated final,
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated final ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      (∀ key, key ∈ final ↔ key ∈ vertices ∨ key ∈ nodes) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children := by
  induction run generalizing data vertices with
  | done => exact ⟨data, vertices, reads, invariant, coverage, by simp, consistent, unique⟩
  | @present node rest before after guard tail ih =>
    have nodeNonzero := nonzero node (by simp)
    have member := (callerRegistrationSnapshot_graphMembership memory reads invariant coverage nodeNonzero).mp guard
    obtain ⟨updated, final, nextReads, nextInvariant, nextCoverage, members, nextConsistent, nextUnique⟩ :=
      ih memory reads invariant consistent unique coverage rootRead (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, nextReads, nextInvariant, nextCoverage, ?_, nextConsistent, nextUnique⟩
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
    obtain ⟨nextData, nextReads, nextInvariant, nextConsistent, nextUnique⟩ := sourceCallerInsertionRegisterRun_snapshotConsistency
      memory reads invariant consistent unique nodeNonzero fresh rootRead head
    have nextMemory := sourceCallerInsertionRegisterRun_memory memory head
    have nextCoverage := sourceCallerInsertionRegisterRun_keyCoverage memory different coverage head
    have nextRoot : readAttribute middle.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute, sourceCallerInsertionRegisterRun_attributeFrame memory head] using rootRead
    obtain ⟨updated, final, lastReads, lastInvariant, lastCoverage, members, lastConsistent, lastUnique⟩ :=
      ih nextMemory nextReads nextInvariant nextConsistent nextUnique nextCoverage nextRoot (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, lastReads, lastInvariant, lastCoverage, ?_, lastConsistent, lastUnique⟩
    intro key
    simpa only [List.mem_cons, or_assoc, or_comm, or_left_comm] using members key


private theorem rootGraph_objects {before after : OwnedHeap} {root : Int}
    {dictionary cell : Nat} (run : SourceCallerRootGraphRun root dictionary cell before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceRedSeqStateRun_registrationSnapshotConsistency {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceRedSeqStateRun layout root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live run)
  have coverage := sourceRedSeqStateRun_keyCoverage live run
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live run
  have virtual : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,typed,constructorAttributes,attributePut]
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨data,reads,invariant,consistent,unique⟩ := sourceCallerInitDfsRootRun_snapshotConsistency live nonzero dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (rootGraph_objects successors)
        (existingObjects_trans (rootGraph_objects predecessors) (allocateOwned_existingObjects returnTuple)))
    exact ⟨data,dfsSnapshotReads_existingObjects reads frame,invariant,memory,coverage,virtual,consistent,unique⟩

theorem sourceRedSeqStateRegistration_snapshotConsistency {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (live : StorageLive origin) (rootNonzero : root ≠ 0)
    (init : SourceRedSeqStateRun layout root origin initialized)
    (nonzero : ∀ node, node ∈ nodes → node ≠ 0)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after) :
    ∃ data vertices,
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      (readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0)) ∧
      (∀ key, key ∈ vertices ↔ key = root ∨ key ∈ nodes) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children := by
  obtain ⟨data,reads,invariant,memory,coverage,virtual,consistent,unique⟩ :=
    sourceRedSeqStateRun_registrationSnapshotConsistency live rootNonzero init
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨updated,vertices,nextReads,nextInvariant,nextCoverage,members,nextConsistent,nextUnique⟩ :=
    sourceCallerInsertionRegisterLoop_snapshotConsistency memory different reads invariant consistent unique coverage virtual nonzero registration
  have nextRoot : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simpa only [readAttribute,sourceCallerInsertionRegisterLoop_attributeFrame memory registration] using virtual
  exact ⟨updated,vertices,nextReads,nextInvariant,sourceCallerInsertionRegisterLoop_memory memory registration,
    nextCoverage,nextRoot,(by intro key; simpa using members key),nextConsistent,nextUnique⟩


end LNF.Reducible.DfsD3
