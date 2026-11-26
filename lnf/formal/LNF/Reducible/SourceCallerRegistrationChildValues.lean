module

public import LNF.Reducible.SourceCallerSeedParentRootReads
import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorRowDomains
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerRegistrationConsistency
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerRootRegistrationData
import LNF.Reducible.SourceCallerRootSnapshotReads
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Actual registration produces only integer labels of registered real vertices
in native child rows. Ordered decoding is a separate immediate composition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotChildValues (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  ∀ source row, data.children source = some row →
    ∀ value, value ∈ row → ∃ target, target ∈ vertices ∧ value = .integer target

theorem snapshotDictionaryLists_data_unique {heap : Heap} {address : Nat}
    {first second : Int → Option (List Value)} {firstOrder secondOrder : List Int}
    (left : SnapshotDictionaryLists heap address first firstOrder)
    (right : SnapshotDictionaryLists heap address second secondOrder) : first = second := by
  funext key
  cases read : snapshotStoredEntries heap address key with
  | none => exact ((left.absent key).mp read).trans ((right.absent key).mp read).symm
  | some value =>
    obtain ⟨cell,values,reference,typed,row⟩ := left.cells key value read
    obtain ⟨other,otherValues,otherReference,otherTyped,otherRow⟩ := right.cells key value read
    have same : cell = other := Value.reference.inj (reference.symm.trans otherReference)
    subst other
    have equal := Option.some.inj (typed.symm.trans otherTyped)
    cases equal
    exact row.trans otherRow.symm

theorem initialDfsSnapshot_childValues : SnapshotChildValues initialDfsSnapshotPayload [] := by
  intro source row read value member
  by_cases zero : source = 0
  · have empty : row = [] := by simpa [initialDfsSnapshotPayload,zero] using read.symm
    subst row
    cases member
  · simp [initialDfsSnapshotPayload,zero] at read

theorem snapshotChildValues_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (values : SnapshotChildValues data vertices) (rootData : data.children 0 = some rootValues) :
    SnapshotChildValues (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) := by
  intro source row read value member
  by_cases zero : source = 0
  · have same : row = rootValues ++ [.integer node] := by
      simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero] using read.symm
    rw [same] at member
    rcases List.mem_append.mp member with old | added
    · obtain ⟨target,present,encoded⟩ := values 0 rootValues rootData value old
      exact ⟨target,by simp [present],encoded⟩
    · exact ⟨node,by simp,by simpa using added⟩
  · by_cases atNode : source = node
    · have nodeNonzero : node ≠ 0 := fun equal => zero (atNode.trans equal)
      have empty : row = [] := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode,nodeNonzero] using read.symm
      subst row
      cases member
    · have oldRead : data.children source = some row := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode] using read
      obtain ⟨target,present,encoded⟩ := values source row oldRead value member
      exact ⟨target,by simp [present],encoded⟩

theorem sourceCallerAddNodeDfs_registrationChildValues {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧
      SnapshotChildValues updated (node :: vertices) := by
  obtain ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape⟩ :=
    sourceCallerAddNodeDfs_registrationParentRootShape storage reads invariant consistent unique shape nonzero fresh rootRead run
  have childAbsent : data.children node = none := by
    by_cases absent : data.children node = none
    · exact absent
    · exact False.elim (((invariant.childDomain node).mp absent).elim nonzero fresh)
  have parentAbsent : data.parents node = none := by
    by_cases absent : data.parents node = none
    · exact absent
    · exact False.elim (((invariant.parentDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues,ending,childRoot,intervalRoot,reverseEnd,reverseAbove⟩ := invariant.frontier
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootsRead,rootsTyped⟩ := reads.rootsData
  have result := sourceCallerAddNodeDfs_treeData storage reads.treeTyped rootRead parentRead rootsRead
    parentTyped rootsTyped reads.childrenData childAbsent parentAbsent childRoot run
  have entries := snapshotDictionaryLists_data_unique nextReads.childrenData result.1
  have nextValues := snapshotChildValues_registered (ending := ending) (node := node) values childRoot
  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,?_⟩
  intro source row read value member
  have actual : (registeredDfsSnapshotPayload data node 0 1 ending rootValues).children source = some row := by
    simpa only [registeredDfsSnapshotPayload,entries] using read
  exact nextValues source row actual value member

theorem sourceCallerInitDfsRootRun_childValues {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationChildValues core initial.1
      initialDfsSnapshot_registrationInvariant initialDfsSnapshot_snapshotConsistency.1
      initialDfsSnapshot_snapshotConsistency.2 initialDfsSnapshot_parentRootShape initialDfsSnapshot_childValues nonzero (by simp) initial.2 addRoot


theorem sourceCallerInsertionRegisterRun_childValues {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ updated, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated (node :: vertices) := by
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
    obtain ⟨updated, dfsReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues⟩ := sourceCallerAddNodeDfs_registrationChildValues
      second.storage.core secondReads invariant consistent unique shape values nonzero fresh secondRoot dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have outside := (sourceLnfMaintainedWriteHistory_result third.storage third.lnf
      (sourceLnfAddNodeRun_history third.lnf lnf)).2.2
    exact ⟨updated, dfsSnapshotReads_treeClockFrames third.storage.core dfsReads
      (sourceLnfOutsideFrame_ownedTree outside) (sourceLnfOutsideFrame_clockPayload outside), nextInvariant, nextConsistent, nextUnique, nextShape, nextValues⟩

theorem sourceCallerInsertionRegisterLoop_childValues {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices)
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
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated final := by
  induction run generalizing data vertices with
  | done => exact ⟨data, vertices, reads, invariant, coverage, by simp, consistent, unique, shape, values⟩
  | @present node rest before after guard tail ih =>
    have nodeNonzero := nonzero node (by simp)
    have member := (callerRegistrationSnapshot_graphMembership memory reads invariant coverage nodeNonzero).mp guard
    obtain ⟨updated, final, nextReads, nextInvariant, nextCoverage, members, nextConsistent, nextUnique, nextShape, nextValues⟩ :=
      ih memory reads invariant consistent unique shape values coverage rootRead (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, nextReads, nextInvariant, nextCoverage, ?_, nextConsistent, nextUnique, nextShape, nextValues⟩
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
    obtain ⟨nextData, nextReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues⟩ := sourceCallerInsertionRegisterRun_childValues
      memory reads invariant consistent unique shape values nodeNonzero fresh rootRead head
    have nextMemory := sourceCallerInsertionRegisterRun_memory memory head
    have nextCoverage := sourceCallerInsertionRegisterRun_keyCoverage memory different coverage head
    have nextRoot : readAttribute middle.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute, sourceCallerInsertionRegisterRun_attributeFrame memory head] using rootRead
    obtain ⟨updated, final, lastReads, lastInvariant, lastCoverage, members, lastConsistent, lastUnique, lastShape, lastValues⟩ :=
      ih nextMemory nextReads nextInvariant nextConsistent nextUnique nextShape nextValues nextCoverage nextRoot (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, lastReads, lastInvariant, lastCoverage, ?_, lastConsistent, lastUnique, lastShape, lastValues⟩
    intro key
    simpa only [List.mem_cons, or_assoc, or_comm, or_left_comm] using members key


private theorem rootGraph_objects {before after : OwnedHeap} {root : Int}
    {dictionary cell : Nat} (run : SourceCallerRootGraphRun root dictionary cell before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceRedSeqStateRun_childValues {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceRedSeqStateRun layout root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live run)
  have coverage := sourceRedSeqStateRun_keyCoverage live run
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live run
  have virtual : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,typed,constructorAttributes,attributePut]
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨data,reads,invariant,consistent,unique,shape,values⟩ := sourceCallerInitDfsRootRun_childValues live nonzero dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (rootGraph_objects successors)
        (existingObjects_trans (rootGraph_objects predecessors) (allocateOwned_existingObjects returnTuple)))
    exact ⟨data,dfsSnapshotReads_existingObjects reads frame,invariant,memory,coverage,virtual,consistent,unique,shape,values⟩

theorem sourceRedSeqStateRegistration_childValues {origin initialized after : OwnedHeap}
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
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data vertices := by
  obtain ⟨data,reads,invariant,memory,coverage,virtual,consistent,unique,shape,values⟩ :=
    sourceRedSeqStateRun_childValues live rootNonzero init
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨updated,vertices,nextReads,nextInvariant,nextCoverage,members,nextConsistent,nextUnique,nextShape,nextValues⟩ :=
    sourceCallerInsertionRegisterLoop_childValues memory different reads invariant consistent unique shape values coverage virtual nonzero registration
  have nextRoot : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simpa only [readAttribute,sourceCallerInsertionRegisterLoop_attributeFrame memory registration] using virtual
  exact ⟨updated,vertices,nextReads,nextInvariant,sourceCallerInsertionRegisterLoop_memory memory registration,
    nextCoverage,nextRoot,(by intro key; simpa using members key),nextConsistent,nextUnique,nextShape,nextValues⟩




end LNF.Reducible.DfsD3
