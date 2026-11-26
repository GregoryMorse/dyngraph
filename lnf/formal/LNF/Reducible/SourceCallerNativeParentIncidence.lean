module

public import LNF.Reducible.SourceCallerDeletionProtectedCoverage

public section

/-! Semantic Jungle parent edges bind to actual native predecessor membership.
All graph/parent reads and edge encoding are BEFORE bindings. Their production
and preservation through chronological callers remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerNativeParent_incoming {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {node parent : V}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (parentEdge : C.jungle.parent node = some parent) :
    ∃ cell, readSubscript state.heap (.reference layout.predecessors) (.integer (graph.label (some node))) = some (.reference cell) ∧
      nativeSetMembers state.heap cell (graph.label (some parent)) := by
  have succRead := reads.cellRead (some parent) (by simp)
  have nativeRead : readSubscript state.heap (.reference layout.successors) (.integer (graph.label (some parent))) = some (.reference (graph.cell (some parent))) := by
    simpa only [address] using succRead
  have edge := C.real_tree_edges parent node parentEdge
  have member := (encodeNodes_member graph.label graph.injective (some node) (successors (some parent))).mpr (edges parent node edge)
  have nativeMember : nativeSetMembers state.heap (graph.cell (some parent)) (graph.label (some node)) := by
    simp [nativeSetMembers,nativeIntSetContains,reads.sets (some parent) (by simp),member]
  have nodeSucc : readSubscript state.heap (.reference layout.successors) (.integer (graph.label (some node))) = some (.reference (graph.cell (some node))) := by
    simpa only [address] using reads.cellRead (some node) (by simp)
  have present := (domain.paired (graph.label (some node))).symm.trans (sourceGraphKeyContains_reference memory.storage.successors.typed nodeSucc)
  obtain ⟨cell,predRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
  exact ⟨cell,predRead,(domain.reciprocal nativeRead predRead).mp nativeMember⟩

theorem sourceCallerNativeParent_nonTreeGuard {V : Type u}
    {heap : Heap} {label : Option V → Int} {parentAddress : Nat} {source target : V}
    {C : Configuration V} {parent : Int}
    (binding : readSubscript heap (.reference parentAddress) (.integer (label (some target))) =
      some (sourceNodeValue label (some (C.jungle.parent target))))
    (actual : readSubscript heap (.reference parentAddress) (.integer (label (some target))) = some (.integer parent))
    (nonTree : parent ≠ label (some source)) : C.jungle.parent target ≠ some source := by
  intro same
  rw [same] at binding
  have equal : parent = label (some source) := by
    simpa only [binding,sourceNodeValue,Option.some.injEq,Value.integer.injEq] using actual.symm
  exact nonTree equal

theorem sourceCallerNativeParent_survivingIncidence {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V} {parentAddress : Nat} {parent : Int}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (binding : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))))
    (actual : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) = some (.integer parent))
    (nonTree : parent ≠ graph.label (some source)) :
    ∀ node ∈ [graph.label (some source),graph.label (some target)], node = graph.label (some root) ∨
      ∃ dictionary cell neighbor,
        ((dictionary = layout.successors ∧ (node ≠ graph.label (some source) ∨ neighbor ≠ graph.label (some target))) ∨
         (dictionary = layout.predecessors ∧ (node ≠ graph.label (some target) ∨ neighbor ≠ graph.label (some source)))) ∧
        readSubscript state.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers state.heap cell neighbor := by
  have targetNonTree := sourceCallerNativeParent_nonTreeGuard binding actual nonTree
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

theorem sourceCallerNativeParent_outerReads_survivingIncidence {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout} {loop : SourceLoopLayout (Option V)}
    {successors : Option V → List (Option V)} {C : Configuration V} {root source target : V}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {parent : Int}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : loop.graph = layout.successors)
    (graphReads : GraphInputReads state.heap (loopGraphLayout loop) none successors)
    (reads : SourceOuterReads loop none (some source) (some target) state.heap env tree clock)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (actual : readSubscript state.heap (.reference loop.parent) (.integer (loop.children.label (some target))) = some (.integer parent))
    (nonTree : parent ≠ loop.children.label (some source)) :
    ∀ node ∈ [loop.children.label (some source),loop.children.label (some target)], node = loop.children.label (some root) ∨
      ∃ dictionary cell neighbor,
        ((dictionary = layout.successors ∧ (node ≠ loop.children.label (some source) ∨ neighbor ≠ loop.children.label (some target))) ∨
         (dictionary = layout.predecessors ∧ (node ≠ loop.children.label (some target) ∨ neighbor ≠ loop.children.label (some source)))) ∧
        readSubscript state.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers state.heap cell neighbor := by
  have binding := reads.parentReads (some target)
  rw [parents] at binding
  simpa only [loopGraphLayout] using sourceCallerNativeParent_survivingIncidence memory domain address graphReads edges onlyRoot binding actual nonTree
end LNF.Reducible.DfsD3
