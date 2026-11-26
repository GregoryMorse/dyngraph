module

public import LNF.Reducible.SourceCallerRejectedFreshBodies
import LNF.Reducible.SourceCallerFreshSnapshotRecovery

public section

/-! Whole actual returned-False caller, including outer CURRENT [a,b] guards,
    recovers original six default fields and old graph-set MEMBERSHIP in the
    stated original fresh-key/root1/default domain. No selected-body premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerConstructor_twoFreshRejected_originalSnapshot {origin initialized before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {outcome : SourceRedSeqInsertionOutcome} {initialRoot root source target low ending : Int}
    {capture : SourceLnfClosureCapture} {original : DfsSnapshotPayload} {rootChildren : List Value}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (levelNone : original.level = none) (differentNodes : source ≠ target)
    (childOne : original.children source = none) (childTwo : original.children target = none)
    (parentOne : original.parents source = none) (parentTwo : original.parents target = none)
    (childOrderOne : source ∉ original.childOrder) (childOrderTwo : target ∉ original.childOrder)
    (parentOrderOne : source ∉ original.parentOrder) (parentOrderTwo : target ∉ original.parentOrder)
    (rootData : original.children root = some rootChildren)
    (rootChildOne : Value.integer source ∉ rootChildren) (rootChildTwo : Value.integer target ∉ rootChildren)
    (rootEdgeOne : Value.integer source ∉ original.roots) (rootEdgeTwo : Value.integer target ∉ original.roots)
    (intervalOne : original.intervals source = none) (intervalTwo : original.intervals target = none)
    (intervalOrderOne : source ∉ original.intervalOrder) (intervalOrderTwo : target ∉ original.intervalOrder)
    (rootInterval : original.intervals root = some [.integer low,.integer ending])
    (rootPreTwo : low ≠ ending + 2) (rootPreFour : low ≠ ending + 4)
    (reverseEnd : original.reverse ending = some (.integer root))
    (reverseNext : original.reverse (ending + 1) = none) (reverseLast : original.reverse (ending + 2) = none)
    (reverseThird : original.reverse (ending + 3) = none) (reverseFourth : original.reverse (ending + 4) = none)
    (nextOrderAbsent : ending + 1 ∉ original.reverseOrder) (lastOrderAbsent : ending + 2 ∉ original.reverseOrder)
    (thirdOrderAbsent : ending + 3 ∉ original.reverseOrder) (fourthOrderAbsent : ending + 4 ∉ original.reverseOrder)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (headerOne : headers source = none) (headerTwo : headers target = none) (typeOne : types source = none) (typeTwo : types target = none)
    (succOne : successors source = none) (succTwo : successors target = none) (predOne : predecessors source = none) (predTwo : predecessors target = none)
    (headerOrderOne : source ∉ headerOrder) (headerOrderTwo : target ∉ headerOrder)
    (typeOrderOne : source ∉ typeOrder) (typeOrderTwo : target ∉ typeOrder)
    (succOrderOne : source ∉ successorOrder) (succOrderTwo : target ∉ successorOrder)
    (predOrderOne : source ∉ predecessorOrder) (predOrderTwo : target ∉ predecessorOrder)
    (rootPresent : successors 1 ≠ none)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) (rejected : outcome = .returned false) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  have differentDictionaries := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨first,registered,inserted,withdrawn,cleaned,saved,firstAdd,secondAdd,insert,rollback,firstRemove,secondRemove,members⟩ :=
    sourceRedSeqInsertionRun_twoFreshBodies memory differentDictionaries differentNodes succTyped predTyped succOne succTwo predOne rootPresent run rejected
  have recovered := sourceJointCallerConstructor_twoFreshReject_originalSnapshot live init updates reads rootRead levelNone differentNodes
    childOne childTwo parentOne parentTwo childOrderOne childOrderTwo parentOrderOne parentOrderTwo rootData rootChildOne rootChildTwo rootEdgeOne rootEdgeTwo
    intervalOne intervalTwo intervalOrderOne intervalOrderTwo rootInterval rootPreTwo rootPreFour reverseEnd reverseNext reverseLast reverseThird reverseFourth
    nextOrderAbsent lastOrderAbsent thirdOrderAbsent fourthOrderAbsent headerTyped typeTyped succTyped predTyped headerOne headerTwo typeOne typeTwo
    succOne succTwo predOne predTwo headerOrderOne headerOrderTwo typeOrderOne typeOrderTwo succOrderOne succOrderTwo predOrderOne predOrderTwo
    firstAdd secondAdd insert rollback firstRemove secondRemove
  exact ⟨recovered.1,recovered.2.1,recovered.2.2.1,recovered.2.2.2.1,recovered.2.2.2.2.1,recovered.2.2.2.2.2,members⟩

theorem sourceJointCallerConstructor_repeatedFreshRejected_originalSnapshot {origin initialized before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {outcome : SourceRedSeqInsertionOutcome} {initialRoot node root low ending : Int}
    {capture : SourceLnfClosureCapture} {original : DfsSnapshotPayload} {rootChildren : List Value}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (levelNone : original.level = none)
    (childAbsent : original.children node = none) (parentAbsent : original.parents node = none)
    (childOrderAbsent : node ∉ original.childOrder) (parentOrderAbsent : node ∉ original.parentOrder)
    (rootData : original.children root = some rootChildren)
    (rootChildAbsent : Value.integer node ∉ rootChildren) (rootEdgeAbsent : Value.integer node ∉ original.roots)
    (intervalAbsent : original.intervals node = none) (intervalOrderAbsent : node ∉ original.intervalOrder)
    (rootInterval : original.intervals root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseEnd : original.reverse ending = some (.integer root))
    (reverseNext : original.reverse (ending + 1) = none) (reverseLast : original.reverse (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ original.reverseOrder) (lastOrderAbsent : ending + 2 ∉ original.reverseOrder)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (headerAbsent : headers node = none) (typeAbsent : types node = none)
    (succAbsent : successors node = none) (predAbsent : predecessors node = none)
    (headerOrderAbsent : node ∉ headerOrder) (typeOrderAbsent : node ∉ typeOrder)
    (succOrderAbsent : node ∉ successorOrder) (predOrderAbsent : node ∉ predecessorOrder)
    (rootPresent : successors 1 ≠ none)
    (run : SourceRedSeqInsertionRun layout capture node node before after outcome) (rejected : outcome = .returned false) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ cell, before.owners cell = some graphSuccessorRole → nativeSetMembers after.heap cell = nativeSetMembers before.heap cell) := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  have differentDictionaries := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨registered,inserted,withdrawn,saved,add,insert,rollback,remove,members⟩ :=
    sourceRedSeqInsertionRun_repeatedFreshBody memory differentDictionaries succTyped predTyped succAbsent predAbsent rootPresent run rejected
  have recovered := sourceJointCallerConstructor_singleFreshReject_originalSnapshot live init updates reads rootRead levelNone
    childAbsent parentAbsent childOrderAbsent parentOrderAbsent rootData rootChildAbsent rootEdgeAbsent intervalAbsent intervalOrderAbsent
    rootInterval rootPre reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent headerTyped typeTyped succTyped predTyped
    headerAbsent typeAbsent succAbsent predAbsent headerOrderAbsent typeOrderAbsent succOrderAbsent predOrderAbsent add insert rollback remove
  exact ⟨recovered.1,recovered.2.1,recovered.2.2.1,recovered.2.2.2.1,recovered.2.2.2.2.1,recovered.2.2.2.2.2,members⟩

end LNF.Reducible.DfsD3
