module

public import LNF.Reducible.SourceCallerTwoFreshGraphRecovery
import LNF.Reducible.SourceCallerFreshSnapshotRecovery

public section

/-! SAME complete two-fresh-node caller body returns original six default
    DFS snapshot fields, Tree attributes/five LNF fields/both graph dictionaries.
    Actual constructor/history and capture/restore bind current representation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerConstructor_twoFreshReject_originalSnapshot {origin initialized before first added inserted withdrawn cleaned after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {initialRoot one two root source target low ending : Int}
    {capture : SourceLnfClosureCapture} {captured original : DfsSnapshotPayload} {rootChildren : List Value}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (levelNone : original.level = none) (differentNodes : one ≠ two)
    (childOne : original.children one = none) (childTwo : original.children two = none)
    (parentOne : original.parents one = none) (parentTwo : original.parents two = none)
    (childOrderOne : one ∉ original.childOrder) (childOrderTwo : two ∉ original.childOrder)
    (parentOrderOne : one ∉ original.parentOrder) (parentOrderTwo : two ∉ original.parentOrder)
    (rootData : original.children root = some rootChildren)
    (rootChildOne : Value.integer one ∉ rootChildren) (rootChildTwo : Value.integer two ∉ rootChildren)
    (rootEdgeOne : Value.integer one ∉ original.roots) (rootEdgeTwo : Value.integer two ∉ original.roots)
    (intervalOne : original.intervals one = none) (intervalTwo : original.intervals two = none)
    (intervalOrderOne : one ∉ original.intervalOrder) (intervalOrderTwo : two ∉ original.intervalOrder)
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
    (headerOne : headers one = none) (headerTwo : headers two = none) (typeOne : types one = none) (typeTwo : types two = none)
    (succOne : successors one = none) (succTwo : successors two = none) (predOne : predecessors one = none) (predTwo : predecessors two = none)
    (headerOrderOne : one ∉ headerOrder) (headerOrderTwo : two ∉ headerOrder)
    (typeOrderOne : one ∉ typeOrder) (typeOrderTwo : two ∉ typeOrder)
    (succOrderOne : one ∉ successorOrder) (succOrderTwo : two ∉ successorOrder)
    (predOrderOne : one ∉ predecessorOrder) (predOrderTwo : two ∉ predecessorOrder)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target captured inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootsRead,rootsTyped⟩ := reads.rootsData
  have tree := sourceCallerTwoFreshReject_treeData memory reads.treeTyped rootRead parentRead rootsRead parentTyped rootsTyped reads.childrenData
    differentNodes childOne childTwo parentOne parentTwo childOrderOne childOrderTwo parentOrderOne parentOrderTwo
    rootData rootChildOne rootChildTwo rootEdgeOne rootEdgeTwo firstAdd secondAdd insert rollback firstRemove secondRemove
  have clock := sourceCallerTwoFreshReject_clockData memory rootRead reads.intervalData differentNodes intervalOne intervalTwo intervalOrderOne intervalOrderTwo
    rootInterval rootPreTwo rootPreFour reads.reverseData reverseEnd reverseNext reverseLast reverseThird reverseFourth
    nextOrderAbsent lastOrderAbsent thirdOrderAbsent fourthOrderAbsent firstAdd secondAdd insert rollback firstRemove secondRemove
  have lnf := sourceCallerTwoFreshReject_lnfFields memory headerTyped typeTyped differentNodes headerOne headerTwo typeOne typeTwo
    headerOrderOne headerOrderTwo typeOrderOne typeOrderTwo firstAdd secondAdd insert rollback firstRemove secondRemove
  have graph := sourceCallerTwoFreshReject_graphKeys memory (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2)
    succTyped predTyped differentNodes succOne succTwo predOne predTwo succOrderOne succOrderTwo predOrderOne predOrderTwo
    firstAdd secondAdd insert rollback firstRemove secondRemove
  have treeEqual := tree.2.2.2.2
  have parentCurrent : readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by simpa only [readAttribute,treeEqual] using parentRead
  have rootsCurrent : readAttribute after.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by simpa only [readAttribute,treeEqual] using rootsRead
  have levels : SnapshotLevelReads after.heap layout.dfs.tree original.level := by
    simpa only [levelNone,SnapshotLevelReads,readAttribute,treeEqual] using reads.levelData
  have afterReads : DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original :=
    ⟨by obtain ⟨entries,order,typed⟩ := reads.treeTyped; exact ⟨entries,order,treeEqual.trans typed⟩,
      tree.2.1,reads.childKeysUnique,reads.childKeysComplete,
      ⟨parents,parentCurrent,tree.2.2.1.trans parentTyped⟩,
      ⟨roots,rootsCurrent,tree.2.2.2.1.trans rootsTyped⟩,levels,
      clock.2.1,reads.intervalKeysUnique,reads.intervalKeysComplete,clock.2.2.1.trans reads.reverseData⟩
  exact ⟨tree.1,afterReads,treeEqual,lnf,graph.1,graph.2⟩

end LNF.Reducible.DfsD3
