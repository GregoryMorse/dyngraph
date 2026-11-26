module

public import LNF.Reducible.SourceCallerAcceptedNonAdoptingSnapshot
import LNF.Reducible.SourceCallerCompleteAttributeFrames
import LNF.Reducible.SourceCallerFixedVertexEntry

public section

/-! Fixed-vertex D3 caller histories including accepted non-adopting insertions.
The final native parent predicate classifies actual insertion results; native
snapshot and graph views are derived in chronological order, not assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

inductive SourceRetainedD3Calls {V : Type u} [DecidableEq V]
    (label : Option V → Int) (caller : SourceRedSeqStateLayout) (root : V)
    (parent : Option V → Option (Option V)) :
    List (V × V) → OwnedHeap → List (V × V) → OwnedHeap → Prop where
  | done (edges : List (V × V)) (state : OwnedHeap) :
      SourceRetainedD3Calls label caller root parent edges state edges state
  | reject {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (absent : (source,target) ∉ edges)
      (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ (a,b) ∈ edges)
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
        before middle (.returned false))
      (tail : SourceRetainedD3Calls label caller root parent edges middle final after) :
      SourceRetainedD3Calls label caller root parent edges before final after
  | delete {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (nonTree : parent (some target) ≠ some (some source))
      (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges)
      (head : SourceRedSeqDeletionRun caller capture (label (some root))
        (label (some source)) (label (some target)) before middle (.returned true))
      (tail : SourceRetainedD3Calls label caller root parent
        (sourceRetainedDeleteEdges edges source target) middle final after) :
      SourceRetainedD3Calls label caller root parent edges before final after

  | accept {before middle after : OwnedHeap} {edges final : List (V × V)}
      {source target : V} {capture : SourceLnfClosureCapture}
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
        before middle (.returned true))
      (nonAdoption : sourceTreeParentRead middle.heap (.reference caller.dfs.tree)
        (.integer (label (some target))) ≠ some (.integer (label (some source))))
      (tail : SourceRetainedD3Calls label caller root parent ((source,target)::edges) middle final after) :
      SourceRetainedD3Calls label caller root parent edges before final after

private theorem graphFrame_graphInputReads {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (frame : GraphPayloadFrame before after) : GraphInputReads after.heap graph none successors := by
  have dictionary := (frame _ _ memory.storage.successors.owned
    (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have cells : ∀ node : Option V, node ≠ none → after.heap (graph.cell node) = before.heap (graph.cell node) := by
    intro node real
    have read : readSubscript before.heap (.reference layout.successors) (.integer (graph.label node)) =
        some (.reference (graph.cell node)) := by
      simpa only [address] using reads.cellRead node real
    have owned := sourceCallerGraphReference_owned memory (Or.inl rfl) read
    exact (frame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  refine ⟨?_,?_,?_,reads.realChildren⟩
  · simpa only [address,dictionary] using reads.dictionary
  · intro node real
    simpa only [readSubscript,address,dictionary] using reads.cellRead node real
  · intro node real
    exact (cells node real).trans (reads.sets node real)

theorem sourceRetainedD3Calls_snapshotGraphReads {V : Type} [DecidableEq V]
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
    (calls : SourceRetainedD3Calls graph.label caller root tree.parent edges before final after) :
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
  | @accept before middle after edges final source target capture head nonAdoption tail ih =>
    have sourcePresent : readSubscript before.heap (.reference caller.successors)
        (.integer (graph.label (some source))) ≠ none := by
      have present := reads.cellRead (some source) (by simp)
      simpa only [address,present,ne_eq,reduceCtorEq,not_false_eq_true] using
        (show readSubscript before.heap (.reference graph.dictionary) (.integer (graph.label (some source))) ≠ none from by rw [present]; simp)
    have targetPresent : readSubscript before.heap (.reference caller.successors)
        (.integer (graph.label (some target))) ≠ none := by
      have present := reads.cellRead (some target) (by simp)
      rw [← address,present]; simp
    have currentSnapshot := sourceRedSeqInsertionRun_acceptedNonAdopting_snapshotReads memory sourcePresent targetPresent snapshotReads head nonAdoption
    have currentMemory := sourceRedSeqInsertionRun_memory memory head
    have currentDomain := sourceRedSeqInsertionRun_graphDomain memory different domain head
    have frame := sourceRedSeqInsertionRun_attributeFrame memory head
    have currentField : readAttribute middle.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
      simpa only [readAttribute,frame] using field
    have semantic : ∃ current : Option V → List (Option V), GraphInputReads middle.heap graph none current ∧
        ∀ a b : V, some b ∈ current (some a) ↔ (a = source ∧ b = target) ∨ some b ∈ successors (some a) := by
      cases head with
      | accepted register insert savedReads probe applyOperands apply =>
        have same := sourceCallerInsertionRegisterLoop_existingKeys memory
          (by intro node member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member
              rcases member with rfl | rfl
              · exact sourcePresent
              · exact targetPresent) register
        subst_vars
        obtain ⟨current,currentReads,members⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address reads insert
        have inserted := sourceJointCallerMemory_edge memory insert
        have probed := sourceRedSeqInsertionProbeRun_result inserted savedReads probe
        have applied := sourceLnfInsertionCallbackRun_result probed.1.storage probed.1.lnf apply
        have graphFrame := graphPayloadFrame_trans probed.2.2.2.1 (sourceLnfOutsideFrame_graphPayload applied.2.2)
        exact ⟨current,graphFrame_graphInputReads inserted address currentReads graphFrame,members⟩
    obtain ⟨current,currentReads,members⟩ := semantic
    have currentMatching : ∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ (source,target)::edges := by
      intro a b
      rw [members,matching,List.mem_cons]
      constructor
      · rintro (⟨rfl,rfl⟩ | edge)
        · exact Or.inl rfl
        · exact Or.inr edge
      · rintro (equal | edge)
        · exact Or.inl ⟨congrArg Prod.fst equal,congrArg Prod.snd equal⟩
        · exact Or.inr edge
    have result := ih currentMemory currentDomain currentReads currentField currentSnapshot currentMatching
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

theorem sourceRetainedD3Calls_fromHierarchy {V : Type} [DecidableEq V]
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
    (calls : SourceRetainedD3Calls layout.children.label caller root tree.parent edges before final after) :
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
  have result := sourceRetainedD3Calls_snapshotGraphReads memory different domain graphAddress reads field
    snapshotReads values rootLabel matching calls
  have currentField : readAttribute after.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simpa only [readAttribute,result.2.2.1] using field
  have currentHierarchy := dfsSnapshotReads_hierarchyMemory result.1 layout.children.label_injective
    currentField result.2.2.2.1 values
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2,currentHierarchy⟩

end LNF.Reducible.DfsD3
