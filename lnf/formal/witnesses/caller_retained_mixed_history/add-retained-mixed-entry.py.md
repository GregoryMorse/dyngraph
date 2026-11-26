import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceCallerRetainedMixedHistory.lean')
extra='''
theorem sourceRetainedMixedCalls_fromHierarchy {V : Type} [DecidableEq V]
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {root : V} {tree : HybridTree (Option V)} {data : DfsSnapshotPayload}
    {edges final : List (V × V)}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childAddress : layout.children.dictionary = caller.dfs.successors)
    (graphAddress : layout.graph = caller.successors)
    (hierarchy : HierarchyMemory before layout.children layout.parent tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (rootLabel : layout.children.label (some root) = 1)
    (matching : ∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges)
    (calls : SourceRetainedMixedCalls layout.children.label caller root tree edges before final after) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    after.heap caller.dfs.tree = before.heap caller.dfs.tree ∧
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
    (∃ current : Option V → List (Option V), GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ final) ∧
    ∃ cells : Option V → Nat, ∃ parent : Nat,
      HierarchyMemory after
        ⟨layout.children.label,layout.children.label_injective,caller.dfs.tree,caller.dfs.successors,cells⟩ parent tree := by
  have originalReads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary caller.intervals caller.reverse data := by
    simpa only [treeAddress,childAddress] using snapshotReads
  have values := dfsSnapshotReads_hierarchyValues originalReads hierarchy
  have field : readAttribute before.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simpa only [treeAddress,childAddress] using hierarchy.children.fieldRead
  have result := sourceRetainedMixedCalls_snapshotGraphReads memory different domain graphAddress reads field
    snapshotReads values rootLabel matching calls
  have currentField : readAttribute after.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simpa only [readAttribute,result.2.2.1] using field
  have currentHierarchy := dfsSnapshotReads_hierarchyMemory result.1 layout.children.label_injective
    currentField result.2.2.2.1 values
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2,currentHierarchy⟩
'''
s=p.read_text();assert 'sourceRetainedMixedCalls_fromHierarchy' not in s
p.write_text(s.replace('\nend LNF.Reducible.DfsD3',extra+'\nend LNF.Reducible.DfsD3'))
