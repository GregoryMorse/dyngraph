module

public import LNF.Reducible.SourceCallerRegisteredSeedLayout

public section

/-! Chronological paired graph-add stages, not complete DFS/LNF caller runs.
    The actual edge stages derive graph reads; traversal correspondence remains. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

inductive SourceCallerSeedEdges {V : Type u} (label : Option V → Int)
    (layout : SourceRedSeqStateLayout) : List (V × V) → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCallerSeedEdges label layout [] state state
  | add {source target : V} {edges : List (V × V)} {before middle after : OwnedHeap}
      (head : SourceCallerEdgeRun .add layout.successors layout.predecessors
        (label (some source)) (label (some target)) before middle)
      (tail : SourceCallerSeedEdges label layout edges middle after) :
      SourceCallerSeedEdges label layout ((source,target) :: edges) before after

theorem sourceCallerSeedEdges_memoryDomain {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceCallerSeedEdges label layout edges before after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  induction run with
  | done => exact ⟨memory,domain⟩
  | add head tail ih =>
    exact ih (sourceJointCallerMemory_edge memory head)
      (sourceCallerEdgeRun_graphDomain memory domain head)

theorem sourceCallerSeedEdges_graphInputReads {V : Type u}
    {graph : GraphSourceLayout (Option V)} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap} {successors : Option V → List (Option V)}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (run : SourceCallerSeedEdges graph.label layout edges before after) :
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      ∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges ∨ some b ∈ successors (some a) := by
  induction run generalizing successors with
  | done => exact ⟨successors,reads,by intro a b; simp⟩
  | add head tail ih =>
    obtain ⟨middle,middleReads,step⟩ := sourceCallerEdgeRun_semanticGraphInputReads memory domain address reads head
    obtain ⟨current,currentReads,remaining⟩ := ih (sourceJointCallerMemory_edge memory head)
      (sourceCallerEdgeRun_graphDomain memory domain head) middleReads
    refine ⟨current,currentReads,?_⟩
    intro a b
    rw [remaining a b,step a b]
    simp only [ite_true,List.mem_cons,Prod.mk.injEq]
    constructor
    · intro h; rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h; rcases h with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem sourceRedSeqStateRegistration_seedGraphInputReads {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads after.heap graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have memory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  obtain ⟨graph,labelSame,address,reads⟩ := sourceRedSeqStateRegistration_graphInputReads live init registration label injective covered
  have actual : SourceCallerSeedEdges graph.label layout edges registered after := by
    simpa only [labelSame] using seed
  obtain ⟨current,currentReads,members⟩ := sourceCallerSeedEdges_graphInputReads memory domain address reads actual
  have result := sourceCallerSeedEdges_memoryDomain memory domain seed
  exact ⟨graph,current,labelSame,address,currentReads,by simpa using members,result⟩

end LNF.Reducible.DfsD3
