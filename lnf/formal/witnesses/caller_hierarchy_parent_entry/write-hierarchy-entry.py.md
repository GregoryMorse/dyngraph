import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
prior=(p/'SourceCallerSeededHistoryReads.lean').read_text()
start=prior.index('theorem sourceRedSeqRegistration_seededJungleCalls_firstFiveGraphReads')
main=prior[start:prior.index(' := by',start)]
main=main.replace('sourceRedSeqRegistration_seededJungleCalls_firstFiveGraphReads','sourceRedSeqRegistration_seededHierarchyCalls_firstFiveGraphReads')
main=main.replace('      ∀ (events :', '''      ∀ (children : ChildLayout (Option V)),
        children.tree = layout.dfs.tree → children.dictionary = layout.dfs.successors →
        children.label = label → ∀ (events :''')
main=main.replace('SourceSemanticJungleCallsDomain graph layout root events','SourceSemanticHierarchyCallsDomain graph layout children root events')
text='''import LNF.Reducible.SourceCallerSeededHistoryReads

/-! Semantic hierarchy representation supplies native deletion parent guards.
No AFTER reads are premises. Producing the live BEFORE representation for every
legal paper history remains separate from this source-domain conversion. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem hierarchyMemory_semanticParentEntry {V : Type u}
    {state : OwnedHeap} {children : ChildLayout (Option V)}
    {caller : SourceRedSeqStateLayout} {graph : GraphSourceLayout (Option V)}
    {C : Configuration V} {tree : HybridTree (Option V)} {source target : V}
    (memory : HierarchyMemory state children caller.dfs.parents tree)
    (treeAddress : children.tree = caller.dfs.tree)
    (labels : children.label = graph.label)
    (parents : tree.parent = jungleSourceParent C.jungle)
    (nonTree : C.jungle.parent target ≠ some source) :
    readAttribute state.heap (.reference caller.dfs.tree) "pred" = some (.reference caller.dfs.parents) ∧
    readSubscript state.heap (.reference caller.dfs.parents) (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))) ∧
    readSubscript state.heap (.reference caller.dfs.parents) (.integer (graph.label (some target))) =
      some (.integer (graph.label (C.jungle.parent target))) ∧
    graph.label (C.jungle.parent target) ≠ graph.label (some source) := by
  have field := memory.parentField
  have binding := memory.parentReads (some target)
  rw [parents] at binding
  have decoded : readSubscript state.heap (.reference caller.dfs.parents)
      (.integer (graph.label (some target))) =
      some (sourceNodeValue graph.label (some (C.jungle.parent target))) := by
    simpa only [labels,jungleSourceParent] using binding
  refine ⟨by simpa only [treeAddress] using field,decoded,?_,?_⟩
  · simpa only [sourceNodeValue] using decoded
  · intro equal
    exact nonTree (graph.injective equal)

inductive SourceSemanticHierarchyCallsDomain {V : Type u}
    (graph : GraphSourceLayout (Option V)) (layout : SourceRedSeqStateLayout)
    (children : ChildLayout (Option V)) (root : V) :
    List (SourceSemanticCallerEvent V) → (V → V → Prop) → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) (edges : V → V → Prop) :
      SourceSemanticHierarchyCallsDomain graph layout children root [] edges state state
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {outcome : SourceRedSeqInsertionOutcome}
      {events : List (SourceSemanticCallerEvent V)} {relation : V → V → Prop} {C : Configuration V}
      (head : SourceRedSeqInsertionRun layout capture (graph.label (some source))
        (graph.label (some target)) before middle outcome)
      (edges : ∀ a b, C.edge a b → relation a b)
      (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
      (absent : ¬ relation source target)
      (rest : SourceSemanticHierarchyCallsDomain graph layout children root events
        (sourceSemanticInsertionEdges outcome source target relation) middle after) :
      SourceSemanticHierarchyCallsDomain graph layout children root
        (.insertion source target outcome :: events) relation before after
  | deletion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : V} {outcome : SourceRedSeqDeletionOutcome}
      {events : List (SourceSemanticCallerEvent V)} {relation : V → V → Prop}
      {C : Configuration V} {tree : HybridTree (Option V)}
      (head : SourceRedSeqDeletionRun layout capture 1 (graph.label (some source))
        (graph.label (some target)) before middle outcome)
      (edges : ∀ a b, C.edge a b → relation a b)
      (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
      (hierarchy : HierarchyMemory before children layout.dfs.parents tree)
      (parents : tree.parent = jungleSourceParent C.jungle)
      (nonTree : C.jungle.parent target ≠ some source)
      (rest : SourceSemanticHierarchyCallsDomain graph layout children root events
        (sourceSemanticDeletionEdges outcome source target relation) middle after) :
      SourceSemanticHierarchyCallsDomain graph layout children root
        (.deletion source target outcome :: events) relation before after

theorem sourceSemanticHierarchyCallsDomain_semanticDomain {V : Type u}
    {graph : GraphSourceLayout (Option V)} {layout : SourceRedSeqStateLayout}
    {children : ChildLayout (Option V)} {root : V}
    {events : List (SourceSemanticCallerEvent V)} {relation : V → V → Prop}
    {before after : OwnedHeap}
    (treeAddress : children.tree = layout.dfs.tree) (labels : children.label = graph.label)
    (legal : SourceSemanticHierarchyCallsDomain graph layout children root events relation before after) :
    SourceSemanticJungleCallsDomain graph layout root events relation before after := by
  induction legal with
  | done state edges => exact .done state edges
  | insertion head edges onlyRoot absent rest ih =>
    exact .insertion head edges onlyRoot absent ih
  | deletion head edges onlyRoot hierarchy parents nonTree rest ih =>
    obtain ⟨field,binding,actual,guard⟩ :=
      hierarchyMemory_semanticParentEntry hierarchy treeAddress labels parents nonTree
    exact .deletion head edges onlyRoot field binding actual nonTree ih

'''+main+''' := by
  obtain ⟨graph,successors,labelSame,address,reads,matching,continuation⟩ :=
    sourceRedSeqRegistration_seededJungleCalls_firstFiveGraphReads live init registration
      label injective virtualLabel rootLabel covered seed
  refine ⟨graph,successors,labelSame,address,reads,matching,?_⟩
  intro children treeAddress childDictionary labels events after legal
  exact continuation events after (sourceSemanticHierarchyCallsDomain_semanticDomain treeAddress
    (labels.trans labelSame.symm) legal)

end LNF.Reducible.DfsD3
'''
(p/'SourceCallerHierarchyParentEntry.lean').write_text(text)
