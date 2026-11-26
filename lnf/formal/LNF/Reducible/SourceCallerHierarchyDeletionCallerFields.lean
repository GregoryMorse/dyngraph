module

public import LNF.Reducible.SourceCallerHierarchyDeletionBinderFields
import LNF.Reducible.SourceDeletionPredecessorReads
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceCallerGraphInputTransition

@[expose] public section

/-! Complete accepted non-tree caller deletion preserves represented tree/clock
fields, deriving skipped cleanup from surviving incidence. BEFORE hierarchy and
semantic rooted Configuration remain explicit; no SourceOuterMemory or AFTER oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem hierarchyMemory_afterOwnedTreeFrame {before after : OwnedHeap} {layout : ChildLayout N}
    {parentAddress : Nat} {tree : HybridTree N}
    (memory : HierarchyMemory before layout parentAddress tree) (frame : OwnedTreeFrame before after) :
    HierarchyMemory after layout parentAddress tree := by
  have children := memory.children
  have treeFrame := frame layout.tree .treeAttributes children.treeOwned rfl
  have dictionaryFrame := frame layout.dictionary .childDictionary children.dictionaryOwned rfl
  have parentFrame := frame parentAddress .parentDictionary memory.parentOwner rfl
  obtain ⟨entries, order, typed⟩ := children.dictionaryTyped
  have afterChildren : ChildMemory after.owners after.heap layout (encodedChildren layout tree.children) :=
    ⟨(ownedTreeFrame_attribute frame children.treeOwned "succ").trans children.fieldRead,
      ⟨entries, order, dictionaryFrame.1.trans typed⟩,
      fun node => by simpa only [readSubscript, dictionaryFrame.1] using children.cellRead node,
      fun node => (frame (layout.cell node) _ (children.cellsOwned node) rfl).1.trans (children.arrays node),
      treeFrame.2.trans children.treeOwned, dictionaryFrame.2.trans children.dictionaryOwned,
      fun node => (frame (layout.cell node) _ (children.cellsOwned node) rfl).2.trans (children.cellsOwned node)⟩
  exact ⟨afterChildren,(ownedTreeFrame_attribute frame children.treeOwned "pred").trans memory.parentField,
    fun node => by simpa only [readSubscript,parentFrame.1] using memory.parentReads node,
    parentFrame.2.trans memory.parentOwner⟩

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

theorem sourceRedSeqDeletionBinderRun_hierarchyNonTree_result {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : N} {before after : OwnedHeap} {parentAddress : Nat}
    {tree : HybridTree N} {outcome : SourceLnfDeletionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceRedSeqDeletionBinderRun caller capture (layout.children.label source)
      (layout.children.label target) before after outcome) :
    SourceJointCallerMemory after caller ∧ GraphPayloadFrame before after ∧
      OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  have fieldFrames := sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields callerMemory
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory nonTree run
  have field : readAttribute before.heap (.reference caller.dfs.tree) "succ" =
      some (.reference caller.dfs.successors) := by
    simpa only [treeAddress,childrenAddress] using memory.children.fieldRead
  cases run with
  | returned prepare dfsOperands probe lnfOperands callback =>
    have prepared := sourceCallerDeletionPrepareRun_hierarchyNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    exact ⟨sourceJointCallerMemory_deletion probed.1 callback,
      graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2),fieldFrames⟩
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := sourceCallerDeletionPrepareRun_hierarchyNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    cases restore
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    exact ⟨sourceJointCallerMemory_deletion probed.1 callback,
      graphPayloadFrame_trans probed.2.2.1 (sourceLnfDeletionFrame_graph result.2.2),fieldFrames⟩

theorem sourceRedSeqDeletionRun_hierarchyNonTree_fields {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target : V} {C : Configuration V}
    {successors : Option V → List (Option V)} {before after : OwnedHeap}
    {tree : HybridTree (Option V)} {parentAddress : Nat}
    (callerMemory : SourceJointCallerMemory before caller)
    (domain : SourceCallerGraphDomain before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (reads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (nonTree : tree.parent (some target) ≠ some (some source))
    (run : SourceRedSeqDeletionRun caller capture (layout.children.label (some root))
      (layout.children.label (some source)) (layout.children.label (some target)) before after (.returned true)) :
    SourceJointCallerMemory after caller ∧
    HierarchyMemory after layout.children parentAddress tree ∧
    (∃ current : Option V → List (Option V),
      GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      ∀ a b, some b ∈ current (some a) ↔
        (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)) ∧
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
  have retained := sourceCallerNativeParent_semanticNonTree_survivingIncidence
    callerMemory domain graphAddress reads edges onlyRoot semanticNonTree
  generalize outcomeEq : SourceRedSeqDeletionOutcome.returned true = outcome at run
  cases run with
  | @accepted deleted boundState after data childField snapshotReads remove binder cleanup =>
    have prefixTree := sourceCallerEdgeRun_ownedTreeFrame callerMemory.storage remove
    have deletedMemory := hierarchyMemory_afterOwnedTreeFrame memory prefixTree
    have deletedCaller := sourceJointCallerMemory_edge callerMemory remove
    have bound := sourceRedSeqDeletionBinderRun_hierarchyNonTree_result deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
    have deletedRetained := sourceCallerRemoval_survivingIncidence callerMemory domain.unique retained remove
    have boundRetained := graphFrame_retained deletedCaller deletedRetained bound.2.1
    have same := sourceCallerDeletionCleanupLoop_nonisolated bound.1 boundRetained cleanup
    subst after
    have prefixClock := edge_clockFrame callerMemory.storage remove
    have trees := nodeClock_ownedTreeFrame_trans prefixTree bound.2.2.1
    have clocks := storedRegionFrame_trans prefixClock bound.2.2.2
    obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads
      callerMemory domain graphAddress reads remove
    have registry : GraphCellRegistry deleted (loopGraphLayout layout).dictionary := by
      simpa only [loopGraphLayout,graphAddress] using deletedCaller.storage.successors
    have finalReads := graphInputReads_graphPayloadFrame registry currentReads bound.2.1
    refine ⟨bound.1,hierarchyMemory_afterOwnedTreeFrame memory trees,
      ⟨current,finalReads,by simpa using members⟩,trees,clocks,?_,?_⟩
    · exact fun name => ownedTreeFrame_attribute trees memory.children.treeOwned name
    · intro address role owner selected key
      rcases selected with treeRole | clockRole
      · cases key <;> simp [readSubscript,(trees _ _ owner treeRole).1]
      · cases key <;> simp [readSubscript,(clocks _ _ owner clockRole).1]
  | @caught deleted restored reinserted after data outcome snapshotReads remove binder reinsert crosscheck =>
    cases outcome <;> simp [sourceRedSeqDeletionOutcome] at outcomeEq


end LNF.Reducible.DfsD3
