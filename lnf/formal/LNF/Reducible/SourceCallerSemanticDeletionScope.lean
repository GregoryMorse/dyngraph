module

public import LNF.Reducible.SourceCallerMixedRowDomains

public section

/-! Semantic non-tree parent binding produces actual native deletion guards
and BEFORE protected scope. No AFTER state is stipulated. Chronological
production of the ordinary semantic bindings remains a separate obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerNativeParent_nonTreeGuard_iff {V : Type u}
    {heap : Heap} {graph : GraphSourceLayout (Option V)} {parentAddress : Nat}
    {source target : V} {C : Configuration V} {parent : Int}
    (binding : readSubscript heap (.reference parentAddress) (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))))
    (actual : readSubscript heap (.reference parentAddress) (.integer (graph.label (some target))) = some (.integer parent)) :
    parent ≠ graph.label (some source) ↔ C.jungle.parent target ≠ some source := by
  constructor
  · exact sourceCallerNativeParent_nonTreeGuard binding actual
  · intro nonTree equal
    have native : parent = graph.label (C.jungle.parent target) := by
      simpa only [sourceNodeValue,Option.some.injEq,Value.integer.injEq] using actual.symm.trans binding
    exact nonTree (graph.injective (native.symm.trans equal))

theorem sourceProtectedDeletionDomain_semantic {V : Type u}
    {state : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V} {parentAddress : Nat} {parent : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (parentField : readAttribute state.heap (.reference layout.dfs.tree) "pred" = some (.reference parentAddress))
    (binding : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))))
    (actual : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) = some (.integer parent))
    (nonTree : C.jungle.parent target ≠ some source) :
    SourceProtectedDeletionDomain state layout 1 (graph.label (some source)) (graph.label (some target)) outcome := by
  have guard := (sourceCallerNativeParent_nonTreeGuard_iff binding actual).mpr nonTree
  have retained := sourceCallerNativeParent_survivingIncidence memory domain address reads edges onlyRoot binding actual guard
  intro accepted
  exact ⟨parent,.reference parentAddress,domain.unique,parentField,actual,guard,
    by simpa only [rootLabel] using retained⟩

theorem sourceRedSeqDeletionRun_semantic_firstFiveReads {V : Type u}
    {state after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {C : Configuration V} {root source target : V} {parentAddress : Nat} {parent : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory state layout)
    (domain : SourceCallerGraphDomain state layout)
    (different : layout.successors ≠ layout.predecessors)
    (childField : readAttribute state.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (parentTyped : ∃ entries order, state.heap parentAddress = some (.dictionary entries order))
    (coverage : SourceCallerFixedVertexCoverage state layout)
    (virtualLabel : graph.label none = 0)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads state.heap graph none successors)
    (edges : ∀ a b, C.edge a b → some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : graph.label (some root) = 1)
    (parentField : readAttribute state.heap (.reference layout.dfs.tree) "pred" = some (.reference parentAddress))
    (binding : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))))
    (actual : readSubscript state.heap (.reference parentAddress) (.integer (graph.label (some target))) = some (.integer parent))
    (nonTree : C.jungle.parent target ≠ some source)
    (run : SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) state after outcome) :
    ∃ childCell intervalCell : Option V → Nat,
      readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference parentAddress) ∧
      (∃ entries order, after.heap parentAddress = some (.dictionary entries order)) ∧
      (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (graph.label node)) = some (.reference (childCell node))) ∧
      (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (graph.label node)) = some (.reference (intervalCell node))) := by
  have scope := sourceProtectedDeletionDomain_semantic (outcome := outcome) memory domain address reads edges onlyRoot rootLabel parentField binding actual nonTree
  have legal : SourceFixedVertexCompleteCallsDomain layout (.deletion run (.done after)) :=
    .deletion (head := run) scope (.done after)
  exact sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads memory different domain
    childField parentField parentTyped address reads virtualLabel coverage legal


theorem sourceCallerEdgeRun_semanticRows {V : Type u}
    {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {method : NativeGraphSetMethod} {source target : V}
    (memory : SourceJointCallerMemory before layout)
    (domain : SourceCallerGraphDomain before layout)
    (address : graph.dictionary = layout.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors
      (graph.label (some source)) (graph.label (some target)) before after) :
    (∀ node : V, readSubscript after.heap (.reference layout.successors) (.integer (graph.label (some node))) =
      some (.reference (graph.cell (some node)))) ∧
    (∀ a b : V, nativeSetMembers after.heap (graph.cell (some a)) (graph.label (some b)) ↔
      if method = .add then (a = source ∧ b = target) ∨ some b ∈ successors (some a)
      else (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)) := by
  obtain ⟨entries,order,typed⟩ := memory.storage.successors.typed
  have frame := sourceCallerEdgeRun_dictionaryFrame typed run
  have beforeRead : ∀ node : V, readSubscript before.heap (.reference layout.successors) (.integer (graph.label (some node))) =
      some (.reference (graph.cell (some node))) := by
    intro node
    simpa only [address] using reads.cellRead (some node) (by simp)
  have laws := (sourceCallerEdgeRun_rowMembership memory domain.unique run).1
  refine ⟨fun node => ?_,fun a b => ?_⟩
  · simpa only [readSubscript,frame] using beforeRead node
  · have membership : nativeSetMembers before.heap (graph.cell (some a)) (graph.label (some b)) ↔
        some b ∈ successors (some a) := by
      simpa [nativeSetMembers,nativeIntSetContains,reads.sets (some a) (by simp)] using encodeNodes_member graph.label graph.injective (some b) (successors (some a))
    have sourceEq : graph.label (some a) = graph.label (some source) ↔ a = source := by
      constructor
      · intro same; exact Option.some.inj (graph.injective same)
      · intro same; rw [same]
    have targetEq : graph.label (some b) = graph.label (some target) ↔ b = target := by
      constructor
      · intro same; exact Option.some.inj (graph.injective same)
      · intro same; rw [same]
    simpa only [sourceEq,targetEq,not_congr sourceEq,not_congr targetEq,membership] using
      laws (graph.label (some a)) (graph.cell (some a)) (graph.label (some b)) (beforeRead a)

end LNF.Reducible.DfsD3
