module

public import LNF.Reducible.SourceCallerSeedRemovalEnvironment
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceDeletionPredecessorReads

public section

/-! Whole accepted non-tree caller deletion: surviving BEFORE incidence derives
skipped cleanup. No Configuration or unchanged AFTER certificate is assumed.
Semantic incidence is an explicit fixed-vertex edge-update domain condition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceCallerEdgeRun_clockPayloadFrame {before after : OwnedHeap}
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

theorem sourceGraphPayloadFrame_retainedIncidence {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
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


@[expose] def SurvivingSemanticIncidence {V : Type u} (successors : Option V → List (Option V))
    (root source target : V) : Prop :=
  ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
    (a = node ∨ b = node) ∧ (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)

theorem sourceCallerGraphInputReads_survivingIncidence {V : Type u}
    {before : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {root source target : V}
    (memory : SourceJointCallerMemory before caller)
    (domain : SourceCallerGraphDomain before caller)
    (address : graph.dictionary = caller.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (retained : SurvivingSemanticIncidence successors root source target) :
    ∀ node ∈ [graph.label (some source),graph.label (some target)],
      node = graph.label (some root) ∨ ∃ dictionary cell neighbor,
        ((dictionary = caller.successors ∧
            (node ≠ graph.label (some source) ∨ neighbor ≠ graph.label (some target))) ∨
         (dictionary = caller.predecessors ∧
            (node ≠ graph.label (some target) ∨ neighbor ≠ graph.label (some source)))) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor := by
  have realInjective : Function.Injective (fun node : V => graph.label (some node)) :=
    fun a b equal => Option.some.inj (graph.injective equal)
  have nativeEdge : ∀ a b : V, some b ∈ successors (some a) →
      nativeSetMembers before.heap (graph.cell (some a)) (graph.label (some b)) := by
    intro a b edge
    have member := (encodeNodes_member graph.label graph.injective (some b) (successors (some a))).mpr edge
    simp [nativeSetMembers,nativeIntSetContains,reads.sets (some a) (by simp),member]
  have realRead : ∀ node : V, readSubscript before.heap (.reference caller.successors)
      (.integer (graph.label (some node))) = some (.reference (graph.cell (some node))) := by
    intro node
    simpa only [address] using reads.cellRead (some node) (by simp)
  have one : ∀ node : V, node ∈ [source,target] →
      graph.label (some node) = graph.label (some root) ∨ ∃ dictionary cell neighbor,
        ((dictionary = caller.successors ∧
            (graph.label (some node) ≠ graph.label (some source) ∨ neighbor ≠ graph.label (some target))) ∨
         (dictionary = caller.predecessors ∧
            (graph.label (some node) ≠ graph.label (some target) ∨ neighbor ≠ graph.label (some source)))) ∧
        readSubscript before.heap (.reference dictionary) (.integer (graph.label (some node))) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor := by
    intro node member
    rcases retained node member with same | ⟨a,b,incident,survives,edge⟩
    · exact Or.inl (congrArg (fun n => graph.label (some n)) same)
    · right
      have encodedSurvives : graph.label (some a) ≠ graph.label (some source) ∨
          graph.label (some b) ≠ graph.label (some target) := by
        rcases survives with different | different
        · exact Or.inl (fun equal => different (realInjective equal))
        · exact Or.inr (fun equal => different (realInjective equal))
      rcases incident with outgoing | incoming
      · subst a
        exact ⟨caller.successors,graph.cell (some node),graph.label (some b),
          Or.inl ⟨rfl,encodedSurvives⟩,realRead node,nativeEdge node b edge⟩
      · subst b
        have present := (domain.paired (graph.label (some node))).symm.trans
          (sourceGraphKeyContains_reference memory.storage.successors.typed (realRead node))
        obtain ⟨cell,predRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
        exact ⟨caller.predecessors,cell,graph.label (some a),Or.inr ⟨rfl,encodedSurvives.symm⟩,
          predRead,(domain.reciprocal (realRead a) predRead).mp (nativeEdge a node edge)⟩
  intro node member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact one source (by simp)
  · exact one target (by simp)

theorem sourceRedSeqDeletionRun_retainedNonTree_fields {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {root source target : V}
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
    (retained : ∀ node ∈ [layout.children.label (some source),layout.children.label (some target)],
      node = layout.children.label (some root) ∨ ∃ dictionary cell neighbor,
        ((dictionary = caller.successors ∧
            (node ≠ layout.children.label (some source) ∨ neighbor ≠ layout.children.label (some target))) ∨
         (dictionary = caller.predecessors ∧
            (node ≠ layout.children.label (some target) ∨ neighbor ≠ layout.children.label (some source)))) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor)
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
  generalize outcomeEq : SourceRedSeqDeletionOutcome.returned true = outcome at run
  cases run with
  | @accepted deleted boundState after data childField snapshotReads remove binder cleanup =>
    have prefixTree := sourceCallerEdgeRun_ownedTreeFrame callerMemory.storage remove
    have deletedMemory := hierarchyMemory_afterOwnedTreeFrame memory prefixTree
    have deletedCaller := sourceJointCallerMemory_edge callerMemory remove
    have bound := sourceRedSeqDeletionBinderRun_hierarchyNonTree_result deletedCaller treeAddress
      childrenAddress intervalAddress reverseAddress graphAddress deletedMemory nonTree binder
    have deletedRetained := sourceCallerRemoval_survivingIncidence callerMemory domain.unique retained remove
    have boundRetained := sourceGraphPayloadFrame_retainedIncidence deletedCaller deletedRetained bound.2.1
    have same := sourceCallerDeletionCleanupLoop_nonisolated bound.1 boundRetained cleanup
    subst after
    have prefixClock := sourceCallerEdgeRun_clockPayloadFrame callerMemory.storage remove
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
