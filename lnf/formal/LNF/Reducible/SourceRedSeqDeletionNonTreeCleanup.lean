module

import LNF.Reducible.SourceRedSeqDeletionNonTreeBinder
public import LNF.Reducible.SourceCallerNativeParentIncidence
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Actual non-tree deletion cleanup derives surviving native incidence from
BEFORE rooted configuration edges. No desired AFTER state or cleanup premise.
Legal-history availability of the BEFORE configuration remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem sourceCallerNativeParent_semanticNonTree_survivingIncidence {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (targetNonTree : C.jungle.parent target ≠ some source) :
    ∀ node ∈ [graph.label (some source),graph.label (some target)], node = graph.label (some root) ∨
      ∃ dictionary cell neighbor,
        ((dictionary = layout.successors ∧ (node ≠ graph.label (some source) ∨ neighbor ≠ graph.label (some target))) ∨
         (dictionary = layout.predecessors ∧ (node ≠ graph.label (some target) ∨ neighbor ≠ graph.label (some source)))) ∧
        readSubscript state.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers state.heap cell neighbor := by
  have incoming := fun node parent edge => sourceCallerNativeParent_incoming memory domain address reads edges (node := node) (parent := parent) edge
  intro node member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · by_cases atRoot : source = root
    · exact Or.inl (by rw [atRoot])
    · cases parentEdge : C.jungle.parent source with
      | none => exact False.elim (atRoot (onlyRoot source parentEdge))
      | some ancestor =>
        obtain ⟨cell,predRead,member⟩ := incoming source ancestor parentEdge
        have different : graph.label (some ancestor) ≠ graph.label (some source) := by
          intro equal
          have same : ancestor = source := Option.some.inj (graph.injective equal)
          subst ancestor
          have strict := C.jungle.parent_strict source
          rw [parentEdge] at strict
          exact Nat.lt_irrefl _ strict
        exact Or.inr ⟨layout.predecessors,cell,graph.label (some ancestor),Or.inr ⟨rfl,Or.inr different⟩,predRead,member⟩
  · by_cases atRoot : target = root
    · exact Or.inl (by rw [atRoot])
    · cases parentEdge : C.jungle.parent target with
      | none => exact False.elim (atRoot (onlyRoot target parentEdge))
      | some ancestor =>
        obtain ⟨cell,predRead,member⟩ := incoming target ancestor parentEdge
        have different : graph.label (some ancestor) ≠ graph.label (some source) := by
          intro equal
          have same : ancestor = source := Option.some.inj (graph.injective equal)
          exact targetNonTree (by simpa only [same] using parentEdge)
        exact Or.inr ⟨layout.predecessors,cell,graph.label (some ancestor),Or.inr ⟨rfl,Or.inr different⟩,predRead,member⟩

private theorem graphFrame_retained {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {root : Int} {nodes : List Int} (memory : SourceJointCallerMemory before layout)
    (retained : ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor)
    (frame : GraphPayloadFrame before after) :
    ∀ node ∈ nodes, node = root ∨ ∃ dictionary cell neighbor,
      (dictionary = layout.successors ∨ dictionary = layout.predecessors) ∧
      readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers after.heap cell neighbor := by
  intro node member
  rcases retained node member with root | ⟨dictionary,cell,neighbor,selected,read,incident⟩
  · exact Or.inl root
  · have owner := sourceCallerGraphReference_owned memory selected read
    have cellFrame := (frame _ _ owner (by simp [GraphPayloadRegion,graphSuccessorRole])).1
    have dictionaryFrame : after.heap dictionary = before.heap dictionary := by
      rcases selected with rfl | rfl
      · exact (frame _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
      · exact (frame _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    exact Or.inr ⟨dictionary,cell,neighbor,selected,
      by simpa only [readSubscript,dictionaryFrame] using read,
      by simpa only [nativeSetMembers,nativeIntSetContains,cellFrame] using incident⟩

theorem sourceRedSeqDeletionBinderRun_nonTree_graphFrame {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {outcome : SourceLnfDeletionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceRedSeqDeletionBinderRun caller capture (layout.children.label source)
      (layout.children.label target) before after outcome) : GraphPayloadFrame before after := by
  have field : readAttribute before.heap (.reference caller.dfs.tree) "succ" =
      some (.reference caller.dfs.successors) := by
    simpa only [treeAddress,childrenAddress] using memory.hierarchy.hierarchy.children.fieldRead
  cases run with
  | returned prepare dfsOperands probe lnfOperands callback =>
    have prepared := sourceCallerDeletionPrepareRun_currentNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    exact graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2)
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := sourceCallerDeletionPrepareRun_currentNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    cases restore
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    exact graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2)

/-- Complete returned-true caller, including cleanup. BEFORE validity is
explicit; the computed tree and clock are derived unchanged through the run. -/
theorem sourceRedSeqDeletionRun_currentNonTree {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target : V} {C : Configuration V}
    {successors : Option V → List (Option V)} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    (callerMemory : SourceJointCallerMemory before caller)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (nonTree : tree.parent (some target) ≠ some (some source))
    (run : SourceRedSeqDeletionRun caller capture (layout.children.label (some root))
      (layout.children.label (some source)) (layout.children.label (some target)) before after (.returned true)) :
    ∃ current : Option V → List (Option V),
      SourceOuterMemory layout none (some source) (some target) current after env tree clock ∧
      SourceJointCallerMemory after caller ∧
      (∀ a b, some b ∈ current (some a) ↔
        (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)) := by
  have semanticNonTree : C.jungle.parent target ≠ some source := by
    intro equal
    apply nonTree
    simp only [parents,jungleSourceParent,equal]
  have reads : GraphInputReads before.heap (loopGraphLayout layout) none successors :=
    ⟨memory.graph.dictionaryTyped,memory.graph.cellRead,memory.graph.sets,memory.graph.realChildren⟩
  have retained := sourceCallerNativeParent_semanticNonTree_survivingIncidence
    callerMemory domain graphAddress reads edges onlyRoot semanticNonTree
  generalize outcomeEq : SourceRedSeqDeletionOutcome.returned true = outcome at run
  cases run with
  | accepted childField snapshotReads remove binder cleanup =>
    obtain ⟨current,deletedMemory,storage,members⟩ := sourceCallerEdgeRun_outerMemory
      callerMemory domain treeAddress.symm childrenAddress.symm intervalAddress.symm
      reverseAddress.symm graphAddress.symm memory remove
    have deletedCaller := sourceJointCallerMemory_edge callerMemory remove
    have bound := sourceRedSeqDeletionBinderRun_currentNonTree deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
    have frame := sourceRedSeqDeletionBinderRun_nonTree_graphFrame deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
    have deletedRetained := sourceCallerRemoval_survivingIncidence callerMemory domain.unique retained remove
    have boundRetained := graphFrame_retained deletedCaller deletedRetained frame
    have same := sourceCallerDeletionCleanupLoop_nonisolated bound.2 boundRetained cleanup
    subst after
    exact ⟨current,bound.1,bound.2,by simpa using members⟩
  | @caught deleted restored reinserted after data outcome snapshotReads remove binder reinsert crosscheck =>
    cases outcome <;> simp [sourceRedSeqDeletionOutcome] at outcomeEq

end LNF.Reducible.DfsD3
