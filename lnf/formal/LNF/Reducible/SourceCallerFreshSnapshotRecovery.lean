module

public import LNF.Reducible.SourceCallerFreshClockRecovery

public section

/-! SAME entire single fresh registration/reject/cleanup BODY recovers all
    six original default DFS snapshot fields plus Tree/LNF/graph dictionaries.
    Ordinary BEFORE data and actual constructor/history bind the result;
    outer endpoint guards, two-node composition and full domains remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerConstructor_singleFreshReject_originalSnapshot {origin initialized before added inserted withdrawn after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {initialRoot node root source target low ending : Int}
    {capture : SourceLnfClosureCapture} {captured original : DfsSnapshotPayload} {rootChildren : List Value}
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
    (add : SourceCallerInsertionRegisterRun layout node before added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target captured inserted withdrawn)
    (remove : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootsRead,rootsTyped⟩ := reads.rootsData
  have tree := sourceJointCallerConstructor_singleFreshReject_treeLnfGraphData live init updates reads.treeTyped rootRead
    parentRead rootsRead parentTyped rootsTyped reads.childrenData childAbsent parentAbsent childOrderAbsent parentOrderAbsent
    rootData rootChildAbsent rootEdgeAbsent headerTyped typeTyped succTyped predTyped headerAbsent typeAbsent succAbsent predAbsent
    headerOrderAbsent typeOrderAbsent succOrderAbsent predOrderAbsent add insert rollback remove
  have clock := sourceJointCallerConstructor_singleFreshReject_clockData live init updates rootRead reads.intervalData intervalAbsent intervalOrderAbsent
    rootInterval rootPre reads.reverseData reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent add insert rollback remove
  have treeEqual := tree.2.2.2.2.1
  have parentCurrent : readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parents) := by
    simpa only [readAttribute,treeEqual] using parentRead
  have rootsCurrent : readAttribute after.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots) := by
    simpa only [readAttribute,treeEqual] using rootsRead
  have levels : SnapshotLevelReads after.heap layout.dfs.tree original.level := by
    simpa only [levelNone,SnapshotLevelReads,readAttribute,treeEqual] using reads.levelData
  have afterReads : DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse original :=
    ⟨by obtain ⟨entries,order,typed⟩ := reads.treeTyped; exact ⟨entries,order,treeEqual.trans typed⟩,
      tree.2.1,reads.childKeysUnique,reads.childKeysComplete,
      ⟨parents,parentCurrent,tree.2.2.1.trans parentTyped⟩,
      ⟨roots,rootsCurrent,tree.2.2.2.1.trans rootsTyped⟩,levels,
      clock.2.1,reads.intervalKeysUnique,reads.intervalKeysComplete,clock.2.2.1.trans reads.reverseData⟩
  exact ⟨tree.1,afterReads,treeEqual,tree.2.2.2.2.2.1,tree.2.2.2.2.2.2.1,tree.2.2.2.2.2.2.2⟩

end LNF.Reducible.DfsD3
