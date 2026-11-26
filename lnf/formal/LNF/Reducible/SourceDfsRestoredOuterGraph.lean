module

public import LNF.Reducible.SourceCallerRollbackGraphMemory

public section

/-! The all17 restored DFS assembly also accepts the graph view decoded from
an actual caller rollback's final sets. The source root derives this helper
input; it does not assume equal native set enumeration before/after. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem dfsSnapshotReads_restoredOuterMemory_graph {layout : SourceLoopLayout N} {root source target : N}
    {successors currentSuccessors : N → List N} {before after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {data : DfsSnapshotPayload}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (old : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (current : DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (treeFrame : after.heap layout.children.tree = before.heap layout.children.tree)
    (core : BackendStorageCore after layout.children.tree layout.children.dictionary layout.intervals layout.reverse)
    (graph : GraphSourceMemory after (loopGraphLayout layout) root currentSuccessors)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none) :
    ∃ childCell intervalCell : N → Nat,
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) root source target currentSuccessors after env tree clock := by
  obtain ⟨⟨childCell, children⟩, ⟨intervalCell, intervals⟩, parents, reverse⟩ :=
    dfsSnapshotReads_relocatedOuterRows memory old current treeFrame
  let next := relocatedOuterLayout layout childCell intervalCell
  have attributes : ∀ name, readAttribute after.heap (.reference layout.children.tree) name =
      readAttribute before.heap (.reference layout.children.tree) name := by
    intro name
    simp only [readAttribute, treeFrame]
  obtain ⟨parentAddress, parentField, parentTyped⟩ := current.parentsData
  have parentSame : parentAddress = layout.parent := Value.reference.inj (Option.some.inj
    (parentField.symm.trans ((attributes "pred").trans memory.hierarchy.hierarchy.parentField)))
  rw [parentSame] at parentTyped
  have reads : SourceOuterReads next root source target after.heap env tree clock :=
    ⟨(attributes "succ").trans memory.hierarchy.hierarchy.children.fieldRead,
      fun node => (children node).1, fun node => (children node).2,
      (attributes "pred").trans memory.hierarchy.hierarchy.parentField,
      parents, ⟨_, _, parentTyped⟩, memory.hierarchy.consistent, memory.hierarchy.unique,
      memory.hierarchy.rootNil, dfsSnapshotReads_restoredLevelTyped memory.hierarchy.levelTyped old current treeFrame mode,
      fun node => (intervals node).1, fun node => (intervals node).2,
      ⟨_, _, current.reverseData⟩, reverse, (attributes "virtual_root").trans memory.rootRead,
      memory.nilOnlyRoot, ⟨memory.bindings.tree, memory.bindings.graph, memory.bindings.intervals,
        memory.bindings.reverse, memory.bindings.source, memory.bindings.target⟩⟩
  have storage : JointBackendStorage after next.children.tree next.children.dictionary next.intervals next.reverse
      (loopGraphLayout next) root currentSuccessors :=
    ⟨core.live, core.fields, core.children, core.clock, graph⟩
  exact ⟨childCell, intervalCell, jointBackendStorage_outerMemory storage reads⟩


end LNF.Reducible.DfsD3
