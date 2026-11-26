import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
old=(p/'SourceCallerSeedOuterReads.lean').read_text()
header=old[old.index('theorem sourceRedSeqStateRegistration_seedOuterMemory'):old.index('    ∃ layout',old.index('theorem sourceRedSeqStateRegistration_seedOuterMemory'))]
header=header.replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_seedNonTree_allFields').replace('(source target : Option V)','(source target : V)')
body='''    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ env successors,
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      tree.parent = registrationSourceParent ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label (some source)) (label (some target)) = some env ∧
      SourceOuterMemory layout none (some source) (some target) successors after env tree clock ∧
      (∀ deleted, SourceCallerEdgeRun .remove caller.successors caller.predecessors
          (label (some source)) (label (some target)) after deleted →
        ∃ current,
          SourceOuterMemory layout none (some source) (some target) current deleted env tree clock ∧
          (∀ a b : V, some b ∈ current (some a) ↔
            (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges) ∧
          (∀ (suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop)
              (produced : SourceTreeEnvironment (Option V)),
            SourceDeletionLiteralRun layout suffix deleted env tree produced →
            SourceOuterMemory layout none (some source) (some target) current
              produced.storage produced.env tree clock ∧
            produced.tree = tree ∧
            ExistingObjectFrame deleted.heap produced.storage.heap ∧
            (∀ name ∈ treeFields,
              readAttribute produced.storage.heap (.reference caller.dfs.tree) name =
                readAttribute deleted.heap (.reference caller.dfs.tree) name) ∧
            (∀ address object, deleted.heap address = some object → ∀ key,
              readSubscript produced.storage.heap (.reference address) key =
                readSubscript deleted.heap (.reference address) key))) := by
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
  refine ⟨layout,tree,clock,env,successors,labelSame,treeAddress,parentSame,call,outer,?_⟩
  intro deleted remove
  have actual : SourceCallerEdgeRun .remove caller.successors caller.predecessors
      (layout.children.label (some source)) (layout.children.label (some target)) after deleted := by
    simpa only [labelSame] using remove
  obtain ⟨current,currentMemory,currentStorage,currentMembers⟩ :=
    sourceCallerEdgeRun_outerMemory memory domain treeAddress.symm childAddress.symm intAddress.symm
      revAddress.symm graphAddress.symm outer actual
  refine ⟨current,currentMemory,?_,?_⟩
  · intro a b
    simpa only [NativeGraphSetMethod.remove.injEq, reduceIte, matching] using currentMembers a b
  · intro suffix produced run
    have result := sourceDeletionLiteral_nativeNonTree_outerMemory currentMemory nonTree run
    have fields := sourceDeletionLiteral_nativeNonTree_allFields currentMemory nonTree run
    exact ⟨result.1,result.2.1,fields.1,by simpa only [treeAddress] using fields.2.1,fields.2.2⟩

end LNF.Reducible.DfsD3
'''
body=body.replace('[NativeGraphSetMethod.remove.injEq, reduceIte, matching]','[reduceIte, matching]')
(p/'SourceCallerSeedNonTreeFields.lean').write_text('''import LNF.Reducible.SourceCallerSeedOuterReads
import LNF.Reducible.SourceCallerEdgeOuterMemory
import LNF.Reducible.SourceDeletionNativeNonTreeFrame

/-! Live caller constructor/registration/paired seed graph, actual graph removal,
then the literal non-tree deletion guard. No desired AFTER representation or
Jungle premise. This is not a full returned-true LNF caller/cleanup history. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

'''+header+body)
