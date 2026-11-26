module

public import LNF.Reducible.SourceCallerRejectedMixedBodies
import LNF.Reducible.SourceCallerFreshSnapshotRecovery

public section

/-! WHOLE actual normal mixed rejecting callers return original six default
    DFS fields and original graph memberships. BEFORE closed keys/incoming/root1
    and actual constructor/history supply domain; no selected-body premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerConstructor_existingFreshRejected_originalSnapshot {origin initialized before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {outcome : SourceRedSeqInsertionOutcome} {initialRoot root source target low ending : Int}
    {capture : SourceLnfClosureCapture} {original : DfsSnapshotPayload} {rootChildren : List Value}
    {oldSuccessor : Nat}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (levelNone : original.level = none)
    (childAbsent : original.children target = none) (parentAbsent : original.parents target = none)
    (childOrderAbsent : target ∉ original.childOrder) (parentOrderAbsent : target ∉ original.parentOrder)
    (rootData : original.children root = some rootChildren)
    (rootChildAbsent : Value.integer target ∉ rootChildren) (rootEdgeAbsent : Value.integer target ∉ original.roots)
    (intervalAbsent : original.intervals target = none) (intervalOrderAbsent : target ∉ original.intervalOrder)
    (rootInterval : original.intervals root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseEnd : original.reverse ending = some (.integer root))
    (reverseNext : original.reverse (ending + 1) = none) (reverseLast : original.reverse (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ original.reverseOrder) (lastOrderAbsent : ending + 2 ∉ original.reverseOrder)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (headerAbsent : headers target = none) (typeAbsent : types target = none)
    (succAbsent : successors target = none) (predAbsent : predecessors target = none)
    (headerOrderAbsent : target ∉ headerOrder) (typeOrderAbsent : target ∉ typeOrder)
    (succOrderAbsent : target ∉ successorOrder) (predOrderAbsent : target ∉ predecessorOrder)
    (rootPresent : successors 1 ≠ none)
    (sourceRead : readSubscript before.heap (.reference layout.successors) (.integer source) = some (.reference oldSuccessor))
    (incoming : source = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer source) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (closed : ∀ member, nativeIntSetContains before.heap (.reference oldSuccessor) member = some true → sourceGraphKeyContains before.heap layout.successors member = some true)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  have differentDictionaries := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨registered,inserted,withdrawn,saved,add,insert,rollback,remove,members⟩ :=
    sourceRedSeqInsertionRun_existingFreshBody memory differentDictionaries succTyped sourceRead succAbsent rootPresent incoming closed run rejected
  have recovered := sourceJointCallerConstructor_singleFreshReject_originalSnapshot live init updates reads rootRead levelNone
    childAbsent parentAbsent childOrderAbsent parentOrderAbsent rootData rootChildAbsent rootEdgeAbsent intervalAbsent intervalOrderAbsent
    rootInterval rootPre reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent headerTyped typeTyped succTyped predTyped
    headerAbsent typeAbsent succAbsent predAbsent headerOrderAbsent typeOrderAbsent succOrderAbsent predOrderAbsent add insert rollback remove
  exact ⟨recovered.1,recovered.2.1,recovered.2.2.1,recovered.2.2.2.1,recovered.2.2.2.2.1,recovered.2.2.2.2.2,members⟩

theorem sourceJointCallerConstructor_freshExistingRejected_originalSnapshot {origin initialized before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {outcome : SourceRedSeqInsertionOutcome} {initialRoot root source target low ending : Int}
    {capture : SourceLnfClosureCapture} {original : DfsSnapshotPayload} {rootChildren : List Value}
    {peerSuccessor oldPredecessor : Nat}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (levelNone : original.level = none)
    (childAbsent : original.children source = none) (parentAbsent : original.parents source = none)
    (childOrderAbsent : source ∉ original.childOrder) (parentOrderAbsent : source ∉ original.parentOrder)
    (rootData : original.children root = some rootChildren)
    (rootChildAbsent : Value.integer source ∉ rootChildren) (rootEdgeAbsent : Value.integer source ∉ original.roots)
    (intervalAbsent : original.intervals source = none) (intervalOrderAbsent : source ∉ original.intervalOrder)
    (rootInterval : original.intervals root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseEnd : original.reverse ending = some (.integer root))
    (reverseNext : original.reverse (ending + 1) = none) (reverseLast : original.reverse (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ original.reverseOrder) (lastOrderAbsent : ending + 2 ∉ original.reverseOrder)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (headerAbsent : headers source = none) (typeAbsent : types source = none)
    (succAbsent : successors source = none) (predAbsent : predecessors source = none)
    (headerOrderAbsent : source ∉ headerOrder) (typeOrderAbsent : source ∉ typeOrder)
    (succOrderAbsent : source ∉ successorOrder) (predOrderAbsent : source ∉ predecessorOrder)
    (rootPresent : successors 1 ≠ none)
    (peerRead : readSubscript before.heap (.reference layout.successors) (.integer target) = some (.reference peerSuccessor))
    (targetRead : readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference oldPredecessor))
    (incoming : target = 1 ∨ ∃ cell witness, readSubscript before.heap (.reference layout.predecessors) (.integer target) = some (.reference cell) ∧ nativeIntSetContains before.heap (.reference cell) witness = some true)
    (closed : ∀ member, nativeIntSetContains before.heap (.reference oldPredecessor) member = some true → sourceGraphKeyContains before.heap layout.successors member = some true)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  have differentDictionaries := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨registered,inserted,withdrawn,saved,add,insert,rollback,remove,members⟩ :=
    sourceRedSeqInsertionRun_freshExistingBody memory differentDictionaries succTyped predTyped succAbsent predAbsent rootPresent peerRead targetRead incoming closed run rejected
  have recovered := sourceJointCallerConstructor_singleFreshReject_originalSnapshot live init updates reads rootRead levelNone
    childAbsent parentAbsent childOrderAbsent parentOrderAbsent rootData rootChildAbsent rootEdgeAbsent intervalAbsent intervalOrderAbsent
    rootInterval rootPre reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent headerTyped typeTyped succTyped predTyped
    headerAbsent typeAbsent succAbsent predAbsent headerOrderAbsent typeOrderAbsent succOrderAbsent predOrderAbsent add insert rollback remove
  exact ⟨recovered.1,recovered.2.1,recovered.2.2.1,recovered.2.2.2.1,recovered.2.2.2.2.1,recovered.2.2.2.2.2,members⟩

end LNF.Reducible.DfsD3
