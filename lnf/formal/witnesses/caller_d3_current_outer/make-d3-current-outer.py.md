import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s='''import LNF.Reducible.SourceCallerRetainedD3History
import LNF.Reducible.SourceDfsRestoredOuterGraph

/-! General chronological D3 histories derive all17 current native reads.
Only ordinary BEFORE caller/graph/snapshot/representation facts are inputs.
The semantic tree/clock are unchanged; row addresses and graph may change. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRetainedD3Calls_currentOuterReads {V : Type} [DecidableEq V]
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {root : V} {source target : Option V} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {data : DfsSnapshotPayload}
    {edges final : List (V × V)}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none source target before.heap env tree clock)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (mode : readAttribute before.heap (.reference caller.dfs.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference caller.dfs.tree) "level" = none)
    (rootLabel : layout.children.label (some root) = 1)
    (matching : ∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges)
    (calls : SourceRetainedD3Calls layout.children.label caller root tree.parent edges before final after) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    after.heap caller.dfs.tree = before.heap caller.dfs.tree ∧
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V),
      GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ final) ∧
      SourceOuterReads (relocatedOuterLayout layout childCell intervalCell) none source target after.heap env tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none source target current after env tree clock := by
  have initialStorage : CallerGraphStorage before layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using memory.storage
  have initial := jointBackendStorage_outerMemory
    (maintainedStorage_currentJoint (callerGraphStorage_successors initialStorage) rfl graphReads) reads
  have result := sourceRetainedD3Calls_fromHierarchy memory different domain treeAddress childAddress graphAddress
    initial.hierarchy.hierarchy graphReads snapshotReads rootLabel matching calls
  obtain ⟨current,currentReads,currentMatching⟩ := result.2.2.2.2.1
  have finalStorage : CallerGraphStorage after layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using result.1.storage
  have finalJoint := maintainedStorage_currentJoint (callerGraphStorage_successors finalStorage) rfl currentReads
  have oldNative : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data := by
    simpa only [treeAddress,childAddress,intervalAddress,reverseAddress] using snapshotReads
  have currentNative : DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data := by
    simpa only [treeAddress,childAddress,intervalAddress,reverseAddress] using result.2.2.2.1
  have frame : after.heap layout.children.tree = before.heap layout.children.tree := by
    simpa only [treeAddress] using result.2.2.1
  obtain ⟨childCell,intervalCell,outer⟩ := dfsSnapshotReads_restoredOuterMemory_graph initial oldNative currentNative frame
    finalStorage.core finalJoint.graph (by simpa only [treeAddress] using mode)
  have currentOuterReads : SourceOuterReads (relocatedOuterLayout layout childCell intervalCell) none source target after.heap env tree clock :=
    ⟨outer.hierarchy.hierarchy.children.fieldRead,outer.hierarchy.hierarchy.children.cellRead,
      outer.hierarchy.hierarchy.children.arrays,outer.hierarchy.hierarchy.parentField,
      outer.hierarchy.hierarchy.parentReads,outer.hierarchy.parentTyped,outer.hierarchy.consistent,
      outer.hierarchy.unique,outer.hierarchy.rootNil,outer.hierarchy.levelTyped,
      outer.events.cellRead,outer.events.cells,outer.events.reverseTyped,outer.events.reverseRead,
      outer.rootRead,outer.nilOnlyRoot,outer.bindings⟩
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,
    childCell,intervalCell,current,currentReads,currentMatching,currentOuterReads,outer⟩

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceCallerD3CurrentOuterReads.lean').write_text(s)
