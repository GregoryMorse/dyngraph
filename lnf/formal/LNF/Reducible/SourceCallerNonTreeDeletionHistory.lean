module

public import LNF.Reducible.SourceCallerHierarchyDeletionCallerFields
public import LNF.Reducible.SourceCallerChronologicalGraphInput

public section

/-! Chronological actual non-tree deletion calls from one represented entry.
The updated Configuration, hierarchy and graph reads are derived at each step.
No per-step native hierarchy witness or AFTER semantic premise is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

def sourceNonTreeDeletionConfiguration {V : Type u} (C : Configuration V)
    (source target : V) (nonTree : C.jungle.parent target ≠ some source) : Configuration V where
  edge := fun a b => (a ≠ source ∨ b ≠ target) ∧ C.edge a b
  jungle := C.jungle
  real_tree_edges := by
    intro a b edge
    refine ⟨?_,C.real_tree_edges a b edge⟩
    by_cases same : a = source
    · right
      intro equal
      subst a
      subst b
      exact nonTree edge
    · exact Or.inl same
  dfs_valid := by
    intro a b edge
    apply C.dfs_valid a b
    rcases edge with ⟨x,y,rfl,rfl,real⟩ | virtual
    · exact Or.inl ⟨x,y,rfl,rfl,real.2⟩
    · exact Or.inr virtual

inductive SourceRedSeqNonTreeDeletionHistory {V : Type u}
    (layout : SourceLoopLayout (Option V)) (caller : SourceRedSeqStateLayout)
    (root : V) (tree : HybridTree (Option V)) :
    List (V × V) → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) :
      SourceRedSeqNonTreeDeletionHistory layout caller root tree [] state state
  | step {before middle after : OwnedHeap} {source target : V}
      {capture : SourceLnfClosureCapture} {deletions : List (V × V)}
      (head : SourceRedSeqDeletionRun caller capture (layout.children.label (some root))
        (layout.children.label (some source)) (layout.children.label (some target))
        before middle (.returned true))
      (nonTree : tree.parent (some target) ≠ some (some source))
      (rest : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions middle after) :
      SourceRedSeqNonTreeDeletionHistory layout caller root tree
        ((source,target) :: deletions) before after

@[expose] def sourceNonTreeDeletionEvents {V : Type u} (deletions : List (V × V)) :
    List (SourceSemanticCallerEvent V) :=
  deletions.map fun edge => .deletion edge.1 edge.2 (.returned true)

theorem sourceRedSeqNonTreeDeletionHistory_hierarchyFields {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {root : V} {C : Configuration V} {tree : HybridTree (Option V)} {parentAddress : Nat}
    {before after : OwnedHeap} {successors : Option V → List (Option V)}
    {deletions : List (V × V)}
    (callerMemory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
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
    (history : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions before after) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    HierarchyMemory after layout.children parentAddress tree ∧
    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after ∧
    ∃ current : Option V → List (Option V),
      GraphInputReads after.heap (loopGraphLayout layout) none current ∧
      SourceSemanticCompleteCallsTrace (sourceNonTreeDeletionEvents deletions) successors current ∧
      (∀ a b, some b ∈ current (some a) ↔
        some b ∈ successors (some a) ∧ (a,b) ∉ deletions) := by
  classical
  induction history generalizing C successors with
  | done state =>
    refine ⟨callerMemory,domain,memory,?_,?_,successors,reads,.done successors,?_⟩
    · intro address role owned isTree
      exact ⟨rfl,rfl⟩
    · intro address role owned member
      exact ⟨rfl,rfl⟩
    · intro a b
      simp
  | @step before middle after source target capture deletions head nonTree rest ih =>
    have step := sourceRedSeqDeletionRun_hierarchyNonTree_fields callerMemory domain
      treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
      parents edges onlyRoot nonTree head
    obtain ⟨current,currentReads,members⟩ := step.2.2.1
    have semanticNonTree : C.jungle.parent target ≠ some source := by
      intro equal
      apply nonTree
      simp only [parents,jungleSourceParent,equal]
    let next := sourceNonTreeDeletionConfiguration C source target semanticNonTree
    have nextEdges : ∀ a b, next.edge a b → some b ∈ current (some a) := by
      intro a b edge
      exact (members a b).mpr ⟨edge.1,edges a b edge.2⟩
    have currentState := sourceRedSeqDeletionRun_result callerMemory different domain head
    have tail := ih (C := next) step.1 currentState.2 step.2.1 currentReads
      parents nextEdges onlyRoot
    obtain ⟨final,finalReads,trace,matching⟩ := tail.2.2.2.2.2
    refine ⟨tail.1,tail.2.1,tail.2.2.1,
      nodeClock_ownedTreeFrame_trans step.2.2.2.1 tail.2.2.2.1,
      storedRegionFrame_trans step.2.2.2.2.1 tail.2.2.2.2.1,
      final,finalReads,?_,?_⟩
    · exact .deletion (by simpa [sourceSemanticDeletionEdges] using members) trace
    · intro a b
      rw [matching,members]
      simp only [List.mem_cons,Prod.mk.injEq,not_or]
      constructor
      · rintro ⟨⟨different,old⟩,remaining⟩
        exact ⟨old,fun equal => different.elim (fun h => h equal.1) (fun h => h equal.2),remaining⟩
      · rintro ⟨old,different,remaining⟩
        have separate : a ≠ source ∨ b ≠ target := by
          by_cases same : a = source
          · exact Or.inr (fun equal => different ⟨same,equal⟩)
          · exact Or.inl same
        exact ⟨⟨separate,old⟩,remaining⟩

theorem sourceRedSeqNonTreeDeletionHistory_allFields {V : Type}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {root : V} {C : Configuration V} {tree : HybridTree (Option V)} {parentAddress : Nat}
    {before after : OwnedHeap} {successors : Option V → List (Option V)}
    {deletions : List (V × V)}
    (callerMemory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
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
    (history : SourceRedSeqNonTreeDeletionHistory layout caller root tree deletions before after) :
    (∀ name, readAttribute after.heap (.reference layout.children.tree) name =
      readAttribute before.heap (.reference layout.children.tree) name) ∧
    (∀ address role, before.owners address = some role →
      (role.isTree = true ∨ CallerClockPayloadRegion role) → ∀ key,
      readSubscript after.heap (.reference address) key =
        readSubscript before.heap (.reference address) key) := by
  have result := sourceRedSeqNonTreeDeletionHistory_hierarchyFields callerMemory different domain
    treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory reads
    parents edges onlyRoot history
  constructor
  · exact fun name => ownedTreeFrame_attribute result.2.2.2.1 memory.children.treeOwned name
  · intro address role owner selected key
    rcases selected with treeRole | clockRole
    · cases key <;> simp [readSubscript,(result.2.2.2.1 _ _ owner treeRole).1]
    · cases key <;> simp [readSubscript,(result.2.2.2.2.1 _ _ owner clockRole).1]

end LNF.Reducible.DfsD3
