import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerSeedNonTreeFields.lean').read_text();header=s[s.index('theorem sourceRedSeqStateRegistration_seedNonTree_allFields'):s.index('    ∃ layout')]
header=header.replace('sourceRedSeqStateRegistration_seedNonTree_allFields {V : Type u}','sourceRedSeqStateRegistration_seedRemoval_deletionEnvironment {V : Type}')
text='''import LNF.Reducible.SourceCallerSeedNonTreeFields
import LNF.Reducible.SourceCallerHierarchyDeletionCallerFields

/-! Chronological live caller tuple/pred binding after actual graph removal,
composed with whole DFS deletion and the LNF deletion binder. Root-protected
cleanup and full accepted mixed histories are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerEdgeRun_outerCallEnvironment {before after : OwnedHeap}
    {caller : SourceRedSeqStateLayout} {method : NativeGraphSetMethod} {x y : Int}
    {env : Environment}
    (memory : SourceJointCallerMemory before caller)
    (call : sourceDfsOuterCallEnvironment before.heap caller.dfsTuple caller.successors x y = some env)
    (run : SourceCallerEdgeRun method caller.successors caller.predecessors x y before after) :
    SourceJointCallerMemory after caller ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors x y = some env := by
  have current := sourceJointCallerMemory_edge memory run
  refine ⟨current,?_⟩
  simpa only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands current.dfsTuple]
    using (show sourceDfsOuterCallEnvironment before.heap caller.dfsTuple caller.successors x y = some env from call)
      |> (by simpa only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands memory.dfsTuple])

'''
# State the reduction directly on the source equality, avoiding tactic-pipe elaboration.
a=text.index('  simpa only');text=text[:a]+'''  simp only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands memory.dfsTuple] at call
  simpa only [sourceDfsOuterCallEnvironment,sourceCallerDfsTupleMemory_operands current.dfsTuple] using call

'''
text+=header+'''    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ env,
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      tree.parent = registrationSourceParent ∧
      (∀ deleted, SourceCallerEdgeRun .remove caller.successors caller.predecessors
          (label (some source)) (label (some target)) after deleted →
        ∃ current,
          SourceJointCallerMemory deleted caller ∧
          sourceDfsOuterCallEnvironment deleted.heap caller.dfsTuple caller.successors
            (label (some source)) (label (some target)) = some env ∧
          (bindEnvironment env "pred" (.reference caller.predecessors)) "pred" =
            some (.reference caller.predecessors) ∧
          SourceOuterMemory layout none (some source) (some target) current deleted
            (bindEnvironment env "pred" (.reference caller.predecessors)) tree clock ∧
          (∀ a b : V, some b ∈ current (some a) ↔
            (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges) ∧
          (∀ produced, SourceDeletionWholeRun caller.dfs.tree caller.dfs.successors
              caller.intervals caller.reverse caller.successors caller.predecessors
              (label (some source)) (label (some target)) deleted produced →
            ExistingObjectFrame deleted.heap produced.heap ∧
              OwnedTreeFrame deleted produced ∧ CallerClockPayloadFrame deleted produced) ∧
          (∀ capture produced outcome,
            SourceRedSeqDeletionBinderRun caller capture (label (some source))
              (label (some target)) deleted produced outcome →
            SourceJointCallerMemory produced caller ∧ GraphPayloadFrame deleted produced ∧
              OwnedTreeFrame deleted produced ∧ CallerClockPayloadFrame deleted produced)) := by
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
  refine ⟨layout,tree,clock,env,labelSame,treeAddress,parentSame,?_⟩
  intro deleted remove
  have actual : SourceCallerEdgeRun .remove caller.successors caller.predecessors
      (layout.children.label (some source)) (layout.children.label (some target)) after deleted := by
    simpa only [labelSame] using remove
  obtain ⟨current,currentMemory,currentStorage,currentMembers⟩ :=
    sourceCallerEdgeRun_outerMemory memory domain treeAddress.symm childAddress.symm intAddress.symm
      revAddress.symm graphAddress.symm outer actual
  have currentCall := sourceCallerEdgeRun_outerCallEnvironment memory call remove
  refine ⟨current,currentCall.1,currentCall.2,by simp [bindEnvironment],
    sourceOuter_afterLocal currentMemory "pred" (.reference caller.predecessors) (by decide),?_,?_,?_⟩
  · intro a b
    simpa [matching] using currentMembers a b
  · intro produced run
    have actualRun : SourceDeletionWholeRun layout.children.tree layout.children.dictionary
        layout.intervals layout.reverse layout.graph caller.predecessors
        (layout.children.label (some source)) (layout.children.label (some target)) deleted produced := by
      simpa only [treeAddress,childAddress,intAddress,revAddress,graphAddress,labelSame] using run
    exact sourceDeletionWhole_hierarchyNonTree_fields currentMemory.live
      currentMemory.hierarchy.hierarchy nonTree actualRun
  · intro capture produced outcome run
    have actualRun : SourceRedSeqDeletionBinderRun caller capture
        (layout.children.label (some source)) (layout.children.label (some target)) deleted produced outcome := by
      simpa only [labelSame] using run
    exact sourceRedSeqDeletionBinderRun_hierarchyNonTree_result currentCall.1 treeAddress childAddress
      intAddress revAddress graphAddress currentMemory.hierarchy.hierarchy nonTree actualRun

end LNF.Reducible.DfsD3
'''
(p/'SourceCallerSeedRemovalEnvironment.lean').write_text(text)
