module

public import LNF.Reducible.SourceSnapshotHierarchyValues
public import LNF.Reducible.SourceCallerRetainedNonTreeFields
import LNF.Reducible.SourceCallerCompleteAttributeFrames
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot

public section

/-! Actual mixed fixed-vertex caller histories: rejected insertions preserve
edges and accepted retained non-tree deletions remove exactly one pair.
Current native views are derived at every chronological step. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def sourceRetainedDeleteEdges {V : Type u} [DecidableEq V]
    (edges : List (V × V)) (source target : V) : List (V × V) :=
  edges.filter fun edge => edge != (source,target)

inductive SourceRetainedMixedCalls {V : Type u} [DecidableEq V]
    (label : Option V → Int) (caller : SourceRedSeqStateLayout) (root : V)
    (parent : Option V → Option (Option V)) :
    List (V × V) → OwnedHeap → List (V × V) → OwnedHeap → Prop where
  | done (edges : List (V × V)) (state : OwnedHeap) :
      SourceRetainedMixedCalls label caller root parent edges state edges state
  | reject {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (absent : (source,target) ∉ edges)
      (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ (a,b) ∈ edges)
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
        before middle (.returned false))
      (tail : SourceRetainedMixedCalls label caller root parent edges middle final after) :
      SourceRetainedMixedCalls label caller root parent edges before final after
  | delete {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (nonTree : parent (some target) ≠ some (some source))
      (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges)
      (head : SourceRedSeqDeletionRun caller capture (label (some root))
        (label (some source)) (label (some target)) before middle (.returned true))
      (tail : SourceRetainedMixedCalls label caller root parent
        (sourceRetainedDeleteEdges edges source target) middle final after) :
      SourceRetainedMixedCalls label caller root parent edges before final after

theorem sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads {V : Type}
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {root source target : V} {capture : SourceLnfClosureCapture}
    {tree : HybridTree (Option V)} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (address : graph.dictionary = caller.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (field : readAttribute before.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors))
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (values : SnapshotHierarchyValues data graph.label tree)
    (nonTree : tree.parent (some target) ≠ some (some source))
    (retained : SurvivingSemanticIncidence successors root source target)
    (run : SourceRedSeqDeletionRun caller capture (graph.label (some root))
      (graph.label (some source)) (graph.label (some target)) before after (.returned true)) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    after.heap caller.dfs.tree = before.heap caller.dfs.tree ∧
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b, some b ∈ current (some a) ↔
        (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a) := by
  obtain ⟨cells,parent,hierarchy⟩ := dfsSnapshotReads_hierarchyMemory memory graph.injective field snapshotReads values
  let layout : SourceLoopLayout (Option V) :=
    ⟨⟨graph.label,graph.injective,caller.dfs.tree,caller.dfs.successors,cells⟩,
      parent,caller.intervals,caller.reverse,(fun _ => 0),0,caller.successors,graph.cell,0,0⟩
  have graphSame : loopGraphLayout layout = graph := by
    cases graph
    cases address
    rfl
  have native := sourceCallerGraphInputReads_survivingIncidence memory domain address reads retained
  have represented : GraphInputReads before.heap (loopGraphLayout layout) none successors := by
    simpa only [graphSame] using reads
  have result := sourceRedSeqDeletionRun_retainedNonTree_fields memory domain
    (layout := layout) rfl rfl rfl rfl rfl hierarchy represented native nonTree run
  have currentDomain := (sourceRedSeqDeletionRun_result memory different domain run).2
  obtain ⟨current,currentReads,members⟩ := result.2.2.1
  exact ⟨result.1,currentDomain,sourceRedSeqDeletionRun_attributeFrame memory run,
    dfsSnapshotReads_treeClockFrames memory.storage.core snapshotReads result.2.2.2.1 result.2.2.2.2.1,
    current,by simpa only [graphSame] using currentReads,members⟩

theorem sourceRetainedMixedCalls_snapshotGraphReads {V : Type} [DecidableEq V]
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {root : V} {tree : HybridTree (Option V)} {data : DfsSnapshotPayload}
    {edges final : List (V × V)}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (address : graph.dictionary = caller.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (field : readAttribute before.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors))
    (snapshotReads : DfsSnapshotReads before.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (values : SnapshotHierarchyValues data graph.label tree)
    (rootLabel : graph.label (some root) = 1)
    (matching : ∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges)
    (calls : SourceRetainedMixedCalls graph.label caller root tree.parent edges before final after) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    after.heap caller.dfs.tree = before.heap caller.dfs.tree ∧
    DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ final := by
  induction calls generalizing successors with
  | done => exact ⟨memory,domain,rfl,snapshotReads,successors,reads,matching⟩
  | @reject before middle after edges final source target capture absent retained head tail ih =>
    have missing : some target ∉ successors (some source) := by
      intro member; exact absent ((matching source target).mp member)
    have incidence : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ some b ∈ successors (some a) := by
      intro node member
      rcases retained node member with atRoot | ⟨a,b,incident,edge⟩
      · exact Or.inl atRoot
      · exact Or.inr ⟨a,b,incident,(matching a b).mpr edge⟩
    obtain ⟨currentMemory,currentDomain,current,currentReads,members,currentSnapshot⟩ :=
      sourceCallerGraphInputReads_retainedRejected_snapshotReads memory different domain address reads snapshotReads rootLabel missing incidence head
    have frame := sourceRedSeqInsertionRun_attributeFrame memory head
    have currentField : readAttribute middle.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
      simpa only [readAttribute,frame] using field
    have result := ih currentMemory currentDomain currentReads currentField currentSnapshot
      (fun a b => (members a b).trans (matching a b))
    exact ⟨result.1,result.2.1,result.2.2.1.trans frame,result.2.2.2⟩
  | @delete before middle after edges final source target capture nonTree retained head tail ih =>
    have incidence : SurvivingSemanticIncidence successors root source target := by
      intro node member
      rcases retained node member with atRoot | ⟨a,b,incident,survives,edge⟩
      · exact Or.inl atRoot
      · exact Or.inr ⟨a,b,incident,survives,(matching a b).mpr edge⟩
    obtain ⟨currentMemory,currentDomain,frame,currentSnapshot,current,currentReads,members⟩ :=
      sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads memory different domain address reads field snapshotReads values nonTree incidence head
    have currentField : readAttribute middle.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
      simpa only [readAttribute,frame] using field
    have currentMatching : ∀ a b : V, some b ∈ current (some a) ↔
        (a,b) ∈ sourceRetainedDeleteEdges edges source target := by
      intro a b
      rw [members,matching]
      simp only [sourceRetainedDeleteEdges,List.mem_filter,bne_iff_ne]
      constructor
      · rintro ⟨separate,edge⟩
        exact ⟨edge,fun equal => separate.elim (fun h => h (congrArg Prod.fst equal)) (fun h => h (congrArg Prod.snd equal))⟩
      · rintro ⟨edge,separate⟩
        by_cases same : a = source
        · exact ⟨Or.inr (fun equal => separate (Prod.ext same equal)),edge⟩
        · exact ⟨Or.inl same,edge⟩
    have result := ih currentMemory currentDomain currentReads currentField currentSnapshot currentMatching
    exact ⟨result.1,result.2.1,result.2.2.1.trans frame,result.2.2.2⟩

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
    (calls : SourceRetainedMixedCalls layout.children.label caller root tree.parent edges before final after) :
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

end LNF.Reducible.DfsD3
