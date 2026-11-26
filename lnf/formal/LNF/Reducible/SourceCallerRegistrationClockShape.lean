module

public import LNF.Reducible.SourceCallerSeedChildReads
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

/-! Native interval/reverse shape from actual construction and registration.
No desired semantic clocks or AFTER payloads occur in the premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotClockShape (data : DfsSnapshotPayload) (vertices : List Int) : Prop :=
  (∀ key row, data.intervals key = some row →
    ∃ low high : Nat, row = [.integer low,.integer high]) ∧
  (∀ stamp value, data.reverse stamp = some value →
    ∃ key, (key = 0 ∨ key ∈ vertices) ∧ value = .integer key)

theorem initialDfsSnapshot_clockShape : SnapshotClockShape initialDfsSnapshotPayload [] := by
  constructor
  · intro key row read
    by_cases zero : key = 0
    · exact ⟨1,2,by simpa [initialDfsSnapshotPayload,zero] using read.symm⟩
    · simp [initialDfsSnapshotPayload,zero] at read
  · intro stamp value read
    by_cases one : stamp = 1
    · exact ⟨0,Or.inl rfl,by simpa [initialDfsSnapshotPayload,initReverseEntries,one] using read.symm⟩
    · by_cases two : stamp = 2
      · exact ⟨0,Or.inl rfl,by simpa [initialDfsSnapshotPayload,initReverseEntries,one,two] using read.symm⟩
      · simp [initialDfsSnapshotPayload,initReverseEntries,one,two] at read

theorem snapshotClockShape_registered {data : DfsSnapshotPayload} {vertices : List Int}
    {node ending : Int} {rootValues : List Value}
    (shape : SnapshotClockShape data vertices)
    (rootData : data.intervals 0 = some [.integer 1,.integer ending]) :
    SnapshotClockShape (registeredDfsSnapshotPayload data node 0 1 ending rootValues) (node :: vertices) := by
  obtain ⟨low,high,same⟩ := shape.1 0 _ rootData
  have endEq : ending = (high : Int) := Value.integer.inj (List.cons.inj (List.cons.inj same).2).1
  constructor
  · intro key row read
    by_cases zero : key = 0
    · refine ⟨1,high + 2,?_⟩
      simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,endEq] using read.symm
    · by_cases atNode : key = node
      · have nonzero : node ≠ 0 := fun equal => zero (atNode.trans equal)
        refine ⟨high,high + 1,?_⟩
        simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode,nonzero,endEq] using read.symm
      · exact shape.1 key row (by simpa [registeredDfsSnapshotPayload,snapshotListDataSet,zero,atNode] using read)
  · intro stamp value read
    by_cases last : stamp = ending + 2
    · exact ⟨0,Or.inl rfl,by simpa [registeredDfsSnapshotPayload,last] using read.symm⟩
    · by_cases next : stamp = ending + 1
      · exact ⟨node,Or.inr (by simp),by simpa [registeredDfsSnapshotPayload,last,next] using read.symm⟩
      · by_cases old : stamp = ending
        · have differentLast : ending ≠ ending + 2 := by omega
          have differentNext : ending ≠ ending + 1 := by omega
          exact ⟨node,Or.inr (by simp),by simpa [registeredDfsSnapshotPayload,old,differentLast,differentNext] using read.symm⟩
        · obtain ⟨key,present,encoded⟩ := shape.2 stamp value
            (by simpa [registeredDfsSnapshotPayload,last,next,old] using read)
          exact ⟨key,present.elim Or.inl (fun member => Or.inr (by simp [member])),encoded⟩

theorem sourceCallerAddNodeDfs_registrationClockShape {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotClockShape data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧
      SnapshotChildValues updated (node :: vertices) ∧ SnapshotClockShape updated (node :: vertices) := by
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
  have nextClock := snapshotClockShape_registered (node := node) (rootValues := rootValues) clock intervalRoot
  refine ⟨updated,nextReads,nextInvariant,nextConsistent,nextUnique,nextShape,nextValues,?_,?_⟩
  · intro key row read
    exact nextClock.1 key row (by simpa only [registeredDfsSnapshotPayload,intervalSame] using read)
  · intro stamp value read
    exact nextClock.2 stamp value (by simpa only [registeredDfsSnapshotPayload,reverseSame] using read)

private theorem clockRootGraph_objects {before after : OwnedHeap} {root : Int}
    {dictionary cell : Nat} (run : SourceCallerRootGraphRun root dictionary cell before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceCallerInitDfsRootRun_clockShape {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] ∧ SnapshotClockShape data [root] := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationClockShape core initial.1
      initialDfsSnapshot_registrationInvariant initialDfsSnapshot_snapshotConsistency.1
      initialDfsSnapshot_snapshotConsistency.2 initialDfsSnapshot_parentRootShape initialDfsSnapshot_childValues initialDfsSnapshot_clockShape nonzero (by simp) initial.2 addRoot


theorem sourceCallerInsertionRegisterRun_clockShape {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotClockShape data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ updated, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧
      SnapshotChildParentConsistency updated.children updated.parents ∧
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated (node :: vertices) ∧ SnapshotClockShape updated (node :: vertices) := by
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
    obtain ⟨updated, dfsReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩ := sourceCallerAddNodeDfs_registrationClockShape
      second.storage.core secondReads invariant consistent unique shape values clock nonzero fresh secondRoot dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have outside := (sourceLnfMaintainedWriteHistory_result third.storage third.lnf
      (sourceLnfAddNodeRun_history third.lnf lnf)).2.2
    exact ⟨updated, dfsSnapshotReads_treeClockFrames third.storage.core dfsReads
      (sourceLnfOutsideFrame_ownedTree outside) (sourceLnfOutsideFrame_clockPayload outside), nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩

theorem sourceCallerInsertionRegisterLoop_clockShape {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes vertices : List Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children)
    (shape : SnapshotParentRootShape data)
    (values : SnapshotChildValues data vertices) (clock : SnapshotClockShape data vertices)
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
      SnapshotUniqueChildLists updated.children ∧ SnapshotParentRootShape updated ∧ SnapshotChildValues updated final ∧ SnapshotClockShape updated final := by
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
    obtain ⟨nextData, nextReads, nextInvariant, nextConsistent, nextUnique, nextShape, nextValues, nextClock⟩ := sourceCallerInsertionRegisterRun_clockShape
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


theorem sourceRedSeqStateRun_clockShape {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceRedSeqStateRun layout root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data [root] ∧ SnapshotClockShape data [root] := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live run)
  have coverage := sourceRedSeqStateRun_keyCoverage live run
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live run
  have virtual : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,typed,constructorAttributes,attributePut]
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨data,reads,invariant,consistent,unique,shape,values,clock⟩ := sourceCallerInitDfsRootRun_clockShape live nonzero dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (clockRootGraph_objects successors)
        (existingObjects_trans (clockRootGraph_objects predecessors) (allocateOwned_existingObjects returnTuple)))
    exact ⟨data,dfsSnapshotReads_existingObjects reads frame,invariant,memory,coverage,virtual,consistent,unique,shape,values,clock⟩

theorem sourceRedSeqStateRegistration_clockShape {origin initialized after : OwnedHeap}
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
      SnapshotUniqueChildLists data.children ∧ SnapshotParentRootShape data ∧ SnapshotChildValues data vertices ∧ SnapshotClockShape data vertices := by
  obtain ⟨data,reads,invariant,memory,coverage,virtual,consistent,unique,shape,values,clock⟩ :=
    sourceRedSeqStateRun_clockShape live rootNonzero init
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨updated,vertices,nextReads,nextInvariant,nextCoverage,members,nextConsistent,nextUnique,nextShape,nextValues,nextClock⟩ :=
    sourceCallerInsertionRegisterLoop_clockShape memory different reads invariant consistent unique shape values clock coverage virtual nonzero registration
  have nextRoot : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simpa only [readAttribute,sourceCallerInsertionRegisterLoop_attributeFrame memory registration] using virtual
  exact ⟨updated,vertices,nextReads,nextInvariant,sourceCallerInsertionRegisterLoop_memory memory registration,
    nextCoverage,nextRoot,(by intro key; simpa using members key),nextConsistent,nextUnique,nextShape,nextValues,nextClock⟩


end LNF.Reducible.DfsD3
