module

public import LNF.Reducible.SourceCallerFreshTreeRecovery

public section

/-! Joint actual constructor/history and SAME single registration/reject/
    cleanup BODY recover original Tree data, five LNF fields and graph keys.
    This combines previous source proofs; clock CONTENT, original graph-set
    membership, outer endpoint guards and all broader caller domains remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerConstructor_singleFreshReject_treeLnfGraphData {origin initialized before added inserted withdrawn after : OwnedHeap} {initialRoot : Int}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload}
    {node root source target : Int} {parents roots : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (treeTyped : ∃ entries order, before.heap layout.dfs.tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference layout.dfs.tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap layout.dfs.successors childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (childOrderAbsent : node ∉ childOrder) (parentOrderAbsent : node ∉ parentOrder)
    (rootData : childData root = some rootValues)
    (rootChildAbsent : Value.integer node ∉ rootValues) (rootEdgeAbsent : Value.integer node ∉ rootsValues)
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
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (remove : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧
      SnapshotDictionaryLists after.heap layout.dfs.successors childData childOrder ∧
      after.heap parents = before.heap parents ∧ after.heap roots = before.heap roots ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  have treeData := sourceJointCallerConstructor_singleFreshReject_treeData live init updates
    treeTyped rootRead parentRead rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent
    childOrderAbsent parentOrderAbsent rootData rootChildAbsent rootEdgeAbsent add insert rollback remove
  have keys := sourceJointCallerConstructor_singleFreshReject_keys live init updates headerTyped typeTyped succTyped predTyped
    headerAbsent typeAbsent succAbsent predAbsent headerOrderAbsent typeOrderAbsent succOrderAbsent predOrderAbsent add insert rollback remove
  exact ⟨treeData.1,treeData.2.1,treeData.2.2.1,treeData.2.2.2.1,treeData.2.2.2.2,
    keys.2.1,keys.2.2.1,keys.2.2.2⟩

end LNF.Reducible.DfsD3
