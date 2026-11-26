module

public import LNF.Reducible.SourceCallerRegistrationClockShape
import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorRowDomains
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerRegistrationConsistency
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerRootClockData
import LNF.Reducible.SourceCallerRootSnapshotReads
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Strict native registration intervals; derived from actual writes, with no AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotIntervalOrder (data : DfsSnapshotPayload) : Prop :=
  ∃ ending : Int, data.intervals 0 = some [.integer 1,.integer ending] ∧
    1 < ending ∧
    (∀ key low high : Int, key ≠ 0 →
      data.intervals key = some [.integer low,.integer high] →
      1 < low ∧ low < high ∧ high < ending) ∧
    (∀ a b alo ahi blo bhi : Int, a ≠ 0 → b ≠ 0 → a ≠ b →
      data.intervals a = some [.integer alo,.integer ahi] →
      data.intervals b = some [.integer blo,.integer bhi] →
      ahi < blo ∨ bhi < alo)

@[expose] def SnapshotOrderedClockShape (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  SnapshotClockShape data vertices ∧ SnapshotIntervalOrder data

theorem initialDfsSnapshot_intervalOrder : SnapshotIntervalOrder initialDfsSnapshotPayload := by
  refine ⟨2, rfl, by omega, ?_, ?_⟩
  · intro key low high nonzero read
    simp [initialDfsSnapshotPayload, nonzero] at read
  · intro a b alo ahi blo bhi nonzero other different read next
    simp [initialDfsSnapshotPayload, nonzero] at read

theorem snapshotIntervalOrder_registered {data : DfsSnapshotPayload}
    {node ending : Int} {rootValues : List Value}
    (ordered : SnapshotIntervalOrder data)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending])
    (nonzero : node ≠ 0) :
    SnapshotIntervalOrder (registeredDfsSnapshotPayload data node 0 1 ending rootValues) := by
  obtain ⟨oldEnd, oldRoot, endGt, bounds, disjoint⟩ := ordered
  have eqEnd : oldEnd = ending := by
    have same := Option.some.inj (oldRoot.symm.trans rootData)
    exact Value.integer.inj (List.cons.inj (List.cons.inj same).2).1
  subst oldEnd
  have row : ∀ key low high : Int, key ≠ 0 →
      (registeredDfsSnapshotPayload data node 0 1 ending rootValues).intervals key =
        some [.integer low,.integer high] →
      (key = node ∧ low = ending ∧ high = ending + 1) ∨
      (key ≠ node ∧ data.intervals key = some [.integer low,.integer high]) := by
    intro key low high nz read
    by_cases atNode : key = node
    · left
      have same : [Value.integer ending, .integer (ending + 1)] = [.integer low,.integer high] := by
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,nz,atNode,nonzero] using read
      exact ⟨atNode, (Value.integer.inj (List.cons.inj same).1).symm,
        (Value.integer.inj (List.cons.inj (List.cons.inj same).2).1).symm⟩
    · exact Or.inr ⟨atNode, by simpa [registeredDfsSnapshotPayload,snapshotListDataSet,nz,atNode] using read⟩
  refine ⟨ending + 2, ?_, by omega, ?_, ?_⟩
  · simp [registeredDfsSnapshotPayload,snapshotListDataSet]
  · intro key low high nz read
    rcases row key low high nz read with ⟨same,lo,hi⟩ | ⟨different,old⟩
    · omega
    · have previous := bounds key low high nz old
      omega
  · intro a b alo ahi blo bhi anz bnz different ar br
    rcases row a alo ahi anz ar with ⟨an,al,ah⟩ | ⟨an,ar⟩
    · rcases row b blo bhi bnz br with ⟨bn,bl,bh⟩ | ⟨bn,br⟩
      · exact False.elim (different (an.trans bn.symm))
      · have previous := bounds b blo bhi bnz br
        right
        omega
    · rcases row b blo bhi bnz br with ⟨bn,bl,bh⟩ | ⟨bn,br⟩
      · have previous := bounds a alo ahi anz ar
        left
        omega
      · exact disjoint a b alo ahi blo bhi anz bnz different ar br

theorem snapshotOrderedClockShape_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (shape : SnapshotOrderedClockShape data vertices)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending]) (nonzero : node ≠ 0) :
    SnapshotOrderedClockShape (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) :=
  ⟨snapshotClockShape_registered shape.1 rootData,
    snapshotIntervalOrder_registered shape.2 rootData nonzero⟩

theorem snapshotOrderedClockShape_congr {data other : DfsSnapshotPayload} {vertices : List Int}
    (shape : SnapshotOrderedClockShape data vertices)
    (intervals : other.intervals = data.intervals) (reverse : other.reverse = data.reverse) :
    SnapshotOrderedClockShape other vertices := by
  rcases shape with ⟨⟨rows,events⟩, ending,root,gt,bounds,disjoint⟩
  exact ⟨⟨by simpa only [intervals] using rows, by simpa only [reverse] using events⟩,
    ending, by simpa only [intervals] using root,gt,
    by simpa only [intervals] using bounds,by simpa only [intervals] using disjoint⟩

theorem sourceCallerAddNodeDfs_registrationIntervalOrder {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotOrderedClockShape data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧
      SnapshotChildValues updated (node :: vertices) ∧ SnapshotOrderedClockShape updated (node :: vertices) := by
  obtain ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues⟩ :=
    sourceCallerAddNodeDfs_registrationChildValues storage reads invariant consistent unique shape values nonzero fresh rootRead run
  have absent : data.intervals node = none := by
    by_cases absent : data.intervals node = none
    · exact absent
    · exact False.elim (((invariant.intervalDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues,ending,childRoot,intervalRoot,reverseEnd,reverseAbove⟩ := invariant.frontier
  have result := sourceCallerAddNodeDfs_clockData storage rootRead reads.intervalData absent intervalRoot
    reads.reverseData reverseEnd (reverseAbove _ (by omega)) (reverseAbove _ (by omega)) run
  have intervalSame := snapshotDictionaryLists_data_unique nextReads.intervalData result.1
  have reverseSame := (Object.dictionary.inj (Option.some.inj (nextReads.reverseData.symm.trans result.2))).1
  have nextClock := snapshotOrderedClockShape_registered (node := node) (rootValues := rootValues) clock intervalRoot nonzero
  exact ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues,
    snapshotOrderedClockShape_congr nextClock intervalSame reverseSame⟩

private theorem clockRootGraph_objects {before after : OwnedHeap} {root : Int}
    {dictionary cell : Nat} (run : SourceCallerRootGraphRun root dictionary cell before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceCallerInitDfsRootRun_registrationIntervalOrder {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] ∧ SnapshotOrderedClockShape data [root] := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationIntervalOrder core initial.1
      initialDfsSnapshot_registrationInvariant initialDfsSnapshot_snapshotConsistency.1
      initialDfsSnapshot_snapshotConsistency.2 initialDfsSnapshot_parentRootShape initialDfsSnapshot_childValues ⟨initialDfsSnapshot_clockShape, initialDfsSnapshot_intervalOrder⟩ nonzero (by simp) initial.2 addRoot


theorem sourceCallerInsertionRegisterRun_registrationIntervalOrder {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotOrderedClockShape data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ updated, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated (node :: vertices) ∧ SnapshotOrderedClockShape updated (node :: vertices) := by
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
    obtain ⟨updated, dfsReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩ := sourceCallerAddNodeDfs_registrationIntervalOrder
      second.storage.core secondReads invariant consistent unique shape values clock nonzero fresh secondRoot dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have outside := (sourceLnfMaintainedWriteHistory_result third.storage third.lnf
      (sourceLnfAddNodeRun_history third.lnf lnf)).2.2
    exact ⟨updated, dfsSnapshotReads_treeClockFrames third.storage.core dfsReads
      (sourceLnfOutsideFrame_ownedTree outside) (sourceLnfOutsideFrame_clockPayload outside), nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩

theorem sourceCallerInsertionRegisterLoop_registrationIntervalOrder {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotOrderedClockShape data vertices)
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
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated final ∧ SnapshotOrderedClockShape updated final := by
  induction run generalizing data vertices with
  | done => exact ⟨data, vertices, reads, invariant, coverage, by simp, consistent, unique, shape, values, clock⟩
  | @present node rest before after guard tail ih =>
    have nodeNonzero := nonzero node (by simp)
    have member := (callerRegistrationSnapshot_graphMembership memory reads invariant coverage nodeNonzero).mp guard
    obtain ⟨updated, final, nextReads, nextInvariant, nextCoverage, members, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩ :=
      ih memory reads invariant consistent unique shape values clock coverage rootRead (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, nextReads, nextInvariant, nextCoverage, ?_, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩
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
    obtain ⟨nextData, nextReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩ := sourceCallerInsertionRegisterRun_registrationIntervalOrder
      memory reads invariant consistent unique shape values clock nodeNonzero fresh rootRead head
    have nextMemory := sourceCallerInsertionRegisterRun_memory memory head
    have nextCoverage := sourceCallerInsertionRegisterRun_keyCoverage memory different coverage head
    have nextRoot : readAttribute middle.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute, sourceCallerInsertionRegisterRun_attributeFrame memory head] using rootRead
    obtain ⟨updated, final, lastReads, lastInvariant, lastCoverage, members, lastConsistent, lastUnique, lastShape, lastValues, lastClock⟩ :=
      ih nextMemory nextReads nextInvariant nextConsistent nextUnique nextShape nextValues nextClock nextCoverage nextRoot (fun key mem => nonzero key (by simp [mem]))
    refine ⟨updated, final, lastReads, lastInvariant, lastCoverage, ?_, lastConsistent, lastUnique, lastShape, lastValues, lastClock⟩
    intro key
    simpa only [List.mem_cons, or_assoc, or_comm, or_left_comm] using members key


theorem sourceRedSeqStateRun_registrationIntervalOrder {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceRedSeqStateRun layout root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] ∧ SnapshotOrderedClockShape data [root] := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live run)
  have coverage := sourceRedSeqStateRun_keyCoverage live run
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live run
  have virtual : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,typed,constructorAttributes,attributePut]
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨data,reads,invariant,consistent,unique,shape,values,clock⟩ := sourceCallerInitDfsRootRun_registrationIntervalOrder live nonzero dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (clockRootGraph_objects successors)
        (existingObjects_trans (clockRootGraph_objects predecessors) (allocateOwned_existingObjects returnTuple)))
    exact ⟨data,dfsSnapshotReads_existingObjects reads frame,invariant,memory,coverage,virtual,consistent,unique,shape,values,clock⟩

theorem sourceRedSeqStateRegistration_registrationIntervalOrder {origin initialized after : OwnedHeap}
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
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data vertices ∧ SnapshotOrderedClockShape data vertices := by
  obtain ⟨data,reads,invariant,memory,coverage,virtual,consistent,unique,shape,values,clock⟩ :=
    sourceRedSeqStateRun_registrationIntervalOrder live rootNonzero init
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨updated,vertices,nextReads,nextInvariant,nextCoverage,members,nextConsistent,nextUnique,nextShape,nextValues,nextClock⟩ :=
    sourceCallerInsertionRegisterLoop_registrationIntervalOrder memory different reads invariant consistent unique shape values clock coverage virtual nonzero registration
  have nextRoot : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simpa only [readAttribute,sourceCallerInsertionRegisterLoop_attributeFrame memory registration] using virtual
  exact ⟨updated,vertices,nextReads,nextInvariant,sourceCallerInsertionRegisterLoop_memory memory registration,
    nextCoverage,nextRoot,(by intro key; simpa using members key),nextConsistent,nextUnique,nextShape,nextValues,nextClock⟩


end LNF.Reducible.DfsD3
