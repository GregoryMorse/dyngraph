import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible');old=(p/'SourceCallerHierarchyDeletionCallerFields.lean').read_text()
helpers=old[old.index('private theorem edge_clockFrame'):old.index('theorem sourceRedSeqDeletionBinderRun_hierarchyNonTree_result')]
helpers=helpers.replace('private theorem edge_clockFrame','theorem sourceCallerEdgeRun_clockPayloadFrame').replace('private theorem graphFrame_retained','theorem sourceGraphPayloadFrame_retainedIncidence')
t=old[old.index('theorem sourceRedSeqDeletionRun_hierarchyNonTree_fields'):old.index('\n\nend LNF.Reducible.DfsD3')]
t=t.replace('sourceRedSeqDeletionRun_hierarchyNonTree_fields','sourceRedSeqDeletionRun_retainedNonTree_fields').replace(' {C : Configuration V}','')
a=t.index('    (parents :');b=t.index('    (nonTree :',a)
t=t[:a]+'''    (retained : ∀ node ∈ [layout.children.label (some source),layout.children.label (some target)],
      node = layout.children.label (some root) ∨ ∃ dictionary cell neighbor,
        ((dictionary = caller.successors ∧
            (node ≠ layout.children.label (some source) ∨ neighbor ≠ layout.children.label (some target))) ∨
         (dictionary = caller.predecessors ∧
            (node ≠ layout.children.label (some target) ∨ neighbor ≠ layout.children.label (some source)))) ∧
        readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
        nativeSetMembers before.heap cell neighbor)
'''+t[b:]
a=t.index('  have semanticNonTree');b=t.index('  generalize outcomeEq',a);t=t[:a]+t[b:]
t=t.replace('graphFrame_retained','sourceGraphPayloadFrame_retainedIncidence').replace('edge_clockFrame','sourceCallerEdgeRun_clockPayloadFrame')
s='''import LNF.Reducible.SourceCallerSeedRemovalEnvironment

/-! Whole accepted non-tree caller deletion: surviving BEFORE incidence derives
skipped cleanup. No Configuration or unchanged AFTER certificate is assumed.
Semantic incidence is an explicit fixed-vertex edge-update domain condition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

'''+helpers+'''
def SurvivingSemanticIncidence {V : Type u} (successors : Option V → List (Option V))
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
      rcases incident with rfl | rfl
      · exact ⟨caller.successors,graph.cell (some node),graph.label (some b),
          Or.inl ⟨rfl,encodedSurvives⟩,realRead node,nativeEdge node b edge⟩
      · have present := (domain.paired (graph.label (some node))).symm.trans
          (sourceGraphKeyContains_reference memory.storage.successors.typed (realRead node))
        obtain ⟨cell,predRead⟩ := graphCellRegistry_keyReference memory.storage.predecessors present
        exact ⟨caller.predecessors,cell,graph.label (some a),Or.inr ⟨rfl,encodedSurvives.symm⟩,
          predRead,(domain.reciprocal (realRead a) predRead).mp (nativeEdge a node edge)⟩
  intro node member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact one source (by simp)
  · exact one target (by simp)

'''+t+'''

end LNF.Reducible.DfsD3
'''
(p/'SourceCallerRetainedNonTreeFields.lean').write_text(s)
# Actual constructor composition uses the derived live memory/hierarchy, no AFTER or initial semantic certificate.
seed=(p/'SourceCallerSeedNonTreeFields.lean').read_text();header=seed[seed.index('theorem sourceRedSeqStateRegistration_seedNonTree_allFields'):seed.index('    ∃ layout')]
header=header.replace('sourceRedSeqStateRegistration_seedNonTree_allFields {V : Type u}','sourceRedSeqStateRegistration_seedRetainedDeletion_fields {V : Type}')
out='''import LNF.Reducible.SourceCallerRetainedNonTreeFields
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+header+'''    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ successors : Option V → List (Option V),
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      tree.parent = registrationSourceParent ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      (SurvivingSemanticIncidence successors root source target →
        ∀ capture produced, SourceRedSeqDeletionRun caller capture 1
          (label (some source)) (label (some target)) after produced (.returned true) →
        SourceJointCallerMemory produced caller ∧
        HierarchyMemory produced layout.children layout.parent tree ∧
        (∃ current, GraphInputReads produced.heap (loopGraphLayout layout) none current ∧
          ∀ a b : V, some b ∈ current (some a) ↔
            (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges) ∧
        OwnedTreeFrame after produced ∧ CallerClockPayloadFrame after produced ∧
        (∀ name, readAttribute produced.heap (.reference caller.dfs.tree) name =
          readAttribute after.heap (.reference caller.dfs.tree) name) ∧
        (∀ address role, after.owners address = some role →
          (role.isTree = true ∨ CallerClockPayloadRegion role) → ∀ key,
          readSubscript produced.heap (.reference address) key =
            readSubscript after.heap (.reference address) key)) := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩ :=
    sourceRedSeqStateRegistration_seedOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed (some source) (some target) window stack visited startupTime windowLow windowHigh
  obtain ⟨graph,seedGraph,graphLabel,graphDictionary,seedReads,seedMatching,seedMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have nonTree : tree.parent (some target) ≠ some (some source) := by
    rw [parentSame]
    simp [registrationSourceParent]
  refine ⟨layout,tree,successors,labelSame,treeAddress,parentSame,matching,?_⟩
  intro incidence capture produced run
  have retained := sourceCallerGraphInputReads_survivingIncidence memory domain graphAddress graphReads incidence
  have actual : SourceRedSeqDeletionRun caller capture (layout.children.label (some root))
      (layout.children.label (some source)) (layout.children.label (some target)) after produced (.returned true) := by
    simpa only [labelSame,rootLabel] using run
  have result := sourceRedSeqDeletionRun_retainedNonTree_fields memory domain treeAddress childAddress
    intAddress revAddress graphAddress outer.hierarchy.hierarchy graphReads retained nonTree actual
  obtain ⟨current,currentReads,currentMembers⟩ := result.2.2.1
  exact ⟨result.1,result.2.1,⟨current,currentReads,by simpa only [matching] using currentMembers⟩,
    result.2.2.2.1,result.2.2.2.2.1,by simpa only [treeAddress] using result.2.2.2.2.2.1,
    result.2.2.2.2.2.2⟩

end LNF.Reducible.DfsD3
'''
(p/'SourceCallerSeedRetainedDeletion.lean').write_text(out)
