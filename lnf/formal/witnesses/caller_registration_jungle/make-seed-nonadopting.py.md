import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerSeedOuterJungle.lean').read_text()
head=s[s.index('theorem '):s.index('    ∃ layout')]
head=head.replace('sourceRedSeqStateRegistration_seedOuterJungle','sourceRedSeqStateRegistration_seedNonAdopting_allFields').replace('{V : Type u}','{V : Type u} [DecidableEq V]').replace('(source target : Option V)','(source target : V)')
rest='''    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ clock : HybridClock (Option V), ∃ env successors, ∃ jungle : Jungle V,
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      layout.intervals = caller.intervals ∧ layout.reverse = caller.reverse ∧
      tree.parent = jungleSourceParent jungle ∧ clock.pre = jungle.pre ∧ clock.post = jungle.post ∧
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple caller.successors
        (label (some source)) (label (some target)) = some env ∧
      SourceOuterMemory layout none (some source) (some target) successors after env tree clock ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      ∀ produced : SourceTreeEnvironment (Option V),
        SourceInsertionLiteralRun layout none (some source) (some target) after env tree produced →
        sourceTreeParentRead produced.storage.heap (.reference caller.dfs.tree)
          (.integer (label (some target))) ≠ some (.integer (label (some source))) →
        ExistingObjectFrame after.heap produced.storage.heap ∧
        (∀ name ∈ treeFields, readAttribute produced.storage.heap (.reference caller.dfs.tree) name =
          readAttribute after.heap (.reference caller.dfs.tree) name) ∧
        (∀ address object, after.heap address = some object → ∀ key,
          readSubscript produced.storage.heap (.reference address) key =
            readSubscript after.heap (.reference address) key) := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer,jungle,parents,pre,post⟩ :=
    sourceRedSeqStateRegistration_seedOuterJungle live init registration label injective virtualLabel rootLabel
      covered scope seed (some source) (some target) window stack visited startupTime windowLow windowHigh
  refine ⟨layout,tree,clock,env,successors,jungle,labelSame,treeAddress,intAddress,revAddress,
    parents,pre,post,call,outer,matching,?_⟩
  intro produced run nonAdoption
  have native : sourceTreeParentRead produced.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some target))) ≠
      some (.integer (layout.children.label (some source))) := by
    simpa only [treeAddress,labelSame] using nonAdoption
  have result := sourceInsertionLiteral_nonAdopting_allFields outer parents pre post run native
  exact ⟨result.1,by simpa only [treeAddress] using result.2.1,result.2.2⟩
'''
(p/'SourceCallerSeedNonAdoptingFields.lean').write_text('import LNF.Reducible.SourceCallerSeedOuterJungle\nimport LNF.Reducible.SourceDfsLiteralCall\n\n/-! Actual non-adopting DFS insertion on the constructed, registered and seeded\nlive caller tuple preserves every original object and its field observations. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\nuniverse u\n\n'+head+rest+'\nend LNF.Reducible.DfsD3\n')
