module

public import LNF.Reducible.SourceCallerD3CurrentOuterReads
import LNF.Reducible.SourceDfsGuardJunglePreservation

public section

/-! SAME semantic Jungle and timestamps at the actual retained-history endpoint.
    Row addresses may relocate; graph edges follow the actual chronological calls.
    BEFORE reads/semantic correspondence are ordinary premises, not AFTER oracles.
    Constructed entry and unrestricted accepted-update histories remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

/-- Exact guard result, including every old object, tree field and native subscript. -/
def SourceD3GuardOutcome {V : Type} (layout : SourceLoopLayout (Option V))
    (source target : V) (successors : Option V → List (Option V))
    (before : OwnedHeap) (tree : HybridTree (Option V)) (clock : HybridClock (Option V))
    (J : LNF.Jungle V) (produced : SourceTreeEnvironment (Option V)) : Prop :=
  SourceOuterMemory layout none (some source) (some target) successors
    produced.storage produced.env produced.tree clock ∧
  produced.tree = tree ∧ produced.tree.parent = jungleSourceParent J ∧
  ExistingObjectFrame before.heap produced.storage.heap ∧
  (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference layout.children.tree) name =
    readAttribute before.heap (.reference layout.children.tree) name) ∧
  (∀ address object, before.heap address = some object → ∀ key,
    readSubscript produced.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key)

/-- Both literal source guards at one actual chronological history endpoint. -/
structure SourceD3JungleGuards {V : Type} [DecidableEq V] (layout : SourceLoopLayout (Option V))
    (source target : V) (successors : Option V → List (Option V))
    (before : OwnedHeap) (env : Environment) (tree : HybridTree (Option V))
    (clock : HybridClock (Option V)) (J : LNF.Jungle V) : Prop where
  insertion : ∀ produced : SourceTreeEnvironment (Option V),
    SourceInsertionLiteralRun layout none (some source) (some target) before env tree produced →
    sourceTreeParentRead produced.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some target))) ≠
        some (.integer (layout.children.label (some source))) →
    SourceD3GuardOutcome layout source target successors before tree clock J produced
  deletion : ∀ predecessor : Nat,
    ∀ suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop,
    ∀ produced : SourceTreeEnvironment (Option V), J.parent target ≠ some source →
    SourceDeletionLiteralRun layout suffix before
      (bindEnvironment env "pred" (.reference predecessor)) tree produced →
    SourceD3GuardOutcome layout source target successors before tree clock J produced

theorem sourceRetainedD3Calls_currentJungleGuards {V : Type} [DecidableEq V]
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {root source target : V} {J : LNF.Jungle V} {env : Environment}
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
    (reads : SourceOuterReads layout none (some source) (some target) before.heap env tree clock)
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (mode : readAttribute before.heap (.reference caller.dfs.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference caller.dfs.tree) "level" = none)
    (rootLabel : layout.children.label (some root) = 1)
    (matching : ∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges)
    (calls : SourceRetainedD3Calls layout.children.label caller root tree.parent edges before final after)
    (parents : tree.parent = jungleSourceParent J)
    (pre : clock.pre = J.pre) (post : clock.post = J.post) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V),
      GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ final) ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell)
        none (some source) (some target) current after env tree clock ∧
      SourceD3JungleGuards (relocatedOuterLayout layout childCell intervalCell)
        source target current after env tree clock J := by
  obtain ⟨finalMemory,finalDomain,treeFrame,snapshotFrame,childCell,intervalCell,current,
    graphReads,currentMatching,currentReads,outer⟩ :=
    sourceRetainedD3Calls_currentOuterReads memory different domain treeAddress childAddress
      intervalAddress reverseAddress graphAddress graphReads reads snapshotReads mode rootLabel matching calls
  refine ⟨childCell,intervalCell,current,graphReads,currentMatching,outer,?_,?_⟩
  · intro produced actual nonAdoption
    exact sourceInsertionLiteral_nonAdopting_jungleMemory outer parents pre post actual nonAdoption
  · intro predecessor suffix produced nonTree actual
    have bound := sourceOuter_afterLocal outer "pred" (.reference predecessor) (by decide)
    exact sourceDeletionLiteral_nonTree_jungleMemory bound parents nonTree actual

end LNF.Reducible.DfsD3
