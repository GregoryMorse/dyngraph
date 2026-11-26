module

public import LNF.Reducible.SourceRedSeqDeletionNonTreeCleanup
public import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceRedSeqDeletionNonTreeBinder

public section

/-! Exact physical payload frame for the logical source heap: actual non-tree
DFS guard, LNF callback, paired removal and derived skipped cleanup. Every
original owned Tree/interval/reverse object is unchanged; no AFTER premise.
This does not discharge legal-history entry validity or native ABI refinement. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem deletionFrame_treeClock {before after : OwnedHeap}
    (frame : SourceLnfDeletionFrame before after) :
    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  constructor
  · intro address role owned member
    cases role <;> simp [StorageRole.isTree] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])
  · intro address role owned member
    cases role <;> simp [CallerClockPayloadRegion] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])

private theorem edge_clockFrame {before after : OwnedHeap}
    {tree children intervals reverse succ pred : Nat} {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerEdgeRun method succ pred x y before after) : CallerClockPayloadFrame before after := by
  obtain ⟨successor,predecessor,middle,successorRead,predecessorRead,successorOwned,predecessorOwned,first,second⟩ :=
    sourceCallerEdgeRun_currentReceivers storage run
  intro address role owned member
  have different : role ≠ graphSuccessorRole := by
    intro equal
    subst role
    simp [graphSuccessorRole,CallerClockPayloadRegion] at member
  have notSuccessor : address ≠ successor :=
    storage_roles_separate before.owners address successor role graphSuccessorRole owned successorOwned different
  have notPredecessor : address ≠ predecessor :=
    storage_roles_separate before.owners address predecessor role graphSuccessorRole owned predecessorOwned different
  exact ⟨(sourceNativeGraphSetRun_addressFrame notPredecessor second).trans
      (sourceNativeGraphSetRun_addressFrame notSuccessor first),
    congrFun (sourceCallerEdgeRun_owners run) address⟩

theorem sourceDeletionWhole_currentNonTree_fields {N : Type}
    {layout : SourceLoopLayout N} {root source target : N} {successors : N → List N}
    {before after : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {pred : Nat}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse layout.graph pred (layout.children.label source) (layout.children.label target) before after) : OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  cases run with
  | returned allocateVisited parentField parentRead different =>
    exact ⟨ownedTreeFrame_allocation memory.live allocateVisited,
      callerClockPayloadFrame_allocate memory.live allocateVisited⟩
  | active allocateVisited actualField actualRead remove subtreeRun lowRead allocateWindow timeRead selector loop =>
    have current := sourceOuter_allocate memory allocateVisited
    have same := Option.some.inj (actualField.symm.trans current.hierarchy.hierarchy.parentField)
    rw [same] at actualRead
    have equal := Option.some.inj ((current.hierarchy.hierarchy.parentReads target).symm.trans actualRead)
    have semantic : tree.parent target = some source :=
      sourceNodeValue_injective layout.children.label layout.children.label_injective
      (by simpa only [sourceNodeValue] using equal)
    exact False.elim (nonTree semantic)

theorem sourceRedSeqDeletionBinderRun_nonTree_fields {N : Type}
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
      (layout.children.label target) before after outcome) : OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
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
    have first := sourceDeletionWhole_currentNonTree_fields memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have second := deletionFrame_treeClock result.2.2
    exact ⟨nodeClock_ownedTreeFrame_trans first.1 second.1,
      storedRegionFrame_trans first.2 second.2⟩
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := sourceCallerDeletionPrepareRun_currentNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    cases restore
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    have first := sourceDeletionWhole_currentNonTree_fields memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have second := deletionFrame_treeClock result.2.2
    exact ⟨nodeClock_ownedTreeFrame_trans first.1 second.1,
      storedRegionFrame_trans first.2 second.2⟩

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

theorem sourceRedSeqDeletionRun_currentNonTree_fields {V : Type}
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
    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after ∧
      (∀ name, readAttribute after.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address role, before.owners address = some role →
        (role.isTree = true ∨ CallerClockPayloadRegion role) → ∀ key,
        readSubscript after.heap (.reference address) key =
          readSubscript before.heap (.reference address) key) := by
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
    have prefixTree := sourceCallerEdgeRun_ownedTreeFrame callerMemory.storage remove
    have prefixClock := edge_clockFrame callerMemory.storage remove
    have suffix := sourceRedSeqDeletionBinderRun_nonTree_fields deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
    have trees := nodeClock_ownedTreeFrame_trans prefixTree suffix.1
    have clocks := storedRegionFrame_trans prefixClock suffix.2
    refine ⟨trees,clocks,?_,?_⟩
    · exact fun name => ownedTreeFrame_attribute trees memory.hierarchy.hierarchy.children.treeOwned name
    · intro address role owner selected key
      rcases selected with treeRole | clockRole
      · cases key <;> simp [readSubscript,(trees _ _ owner treeRole).1]
      · cases key <;> simp [readSubscript,(clocks _ _ owner clockRole).1]
  | @caught deleted restored reinserted after data outcome snapshotReads remove binder reinsert crosscheck =>
    cases outcome <;> simp [sourceRedSeqDeletionOutcome] at outcomeEq


end LNF.Reducible.DfsD3
