import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
p=(f/'SourceCallerSeedOuterReads.lean').read_text()
p=p.replace('import LNF.Reducible.SourceCallerSeedClockReads','import LNF.Reducible.SourceCallerSeedClockReads\nimport LNF.Reducible.SourceCallerRejectedSnapshotHistory\nimport LNF.Reducible.SourceCallerCompleteAttributeFrames')
start=p.index('/-!');end=p.index('set_option',start)
p=p[:start]+'''/-! All17 current observations after actual retained-endpoint rejected-call
histories. Current native row references are reconstructed from the preserved
payload; neither row-address identity nor an AFTER interface is assumed. -/
'''+p[end:]
marker='theorem sourceRedSeqStateRegistration_seedOuterReads'
frame='''theorem sourceRetainedRejectedCalls_attributeFrame {V : Type u}
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {label : Option V → Int} {root : V} {edges : List (V × V)}
    (memory : SourceJointCallerMemory before caller)
    (calls : SourceRetainedRejectedCalls label caller root edges before after) :
    after.heap caller.dfs.tree = before.heap caller.dfs.tree := by
  induction calls with
  | done => rfl
  | step absent retained head tail ih =>
    exact (ih (sourceRedSeqInsertionRun_memory memory head)).trans
      (sourceRedSeqInsertionRun_attributeFrame memory head)

'''
p=p.replace(marker,frame+marker,1)
p=p.replace('sourceRedSeqStateRegistration_seedOuterReads','sourceRedSeqStateRegistration_rejectedCalls_currentOuterReads').replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_rejectedCalls_currentOuterMemory')
p=p.replace('{origin initialized registered after : OwnedHeap}', '{origin initialized registered seeded after : OwnedHeap}')
p=p.replace('(seed : SourceCallerSeedEdges label caller edges registered after)', '(seed : SourceCallerSeedEdges label caller edges registered seeded)\n    (calls : SourceRetainedRejectedCalls label caller root edges seeded after)')
p=p.replace('⟨graph,successors,data,vertices,childCell,intervalCell,children,pre,post,reverse,', '⟨graph,successors,data,vertices,oldChildCell,oldIntervalCell,children,pre,post,reverse,',1)
p=p.replace('consistent,unique,shape,parentReads,level,values,clockShape,intervalRows,reverseRows,\n    childRows,childUnique,childConsistent,rows⟩', 'consistent,unique,shape,oldParentReads,oldLevel,values,clockShape,intervalRows,reverseRows,\n    childRows,childUnique,childConsistent,oldRows⟩',1)
needle='  obtain ⟨parents,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := parentReads'
replacement='''  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [labelSame] using calls
  obtain ⟨currentMemory,currentDomain,current,currentReads,currentMembers,currentSnapshot⟩ :=
    sourceRetainedRejectedCalls_snapshotReads memory different domain address graphReads reads
      (by simpa only [labelSame] using rootLabel) matching actual
  have frame := sourceRetainedRejectedCalls_attributeFrame memory calls
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((exactScope _).mpr ⟨node,rfl⟩)
  obtain ⟨childCell,intervalCell,rows⟩ := dfsRegistrationSnapshot_semanticRows currentSnapshot invariant coverage
  have parentReads := dfsRegistrationSnapshot_semanticParentReads currentSnapshot invariant shape injective virtualLabel
    (fun node => (exactScope _).mpr ⟨node,rfl⟩)
  obtain ⟨parents,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := parentReads
  have noLevel := (sourceRedSeqStateRegistration_levelTyped live init registration seed).1
  have level : LevelDictionaryTyped after.heap (.reference caller.dfs.tree) := by
    intro receiver field
    have same : readAttribute after.heap (.reference caller.dfs.tree) "level" = none := by
      simpa only [readAttribute,frame] using noLevel
    rw [same] at field
    cases field'''
assert needle in p;p=p.replace(needle,replacement,1)
p=p.replace('sourceCallerDfsTupleMemory_operands memory.dfsTuple','sourceCallerDfsTupleMemory_operands currentMemory.dfsTuple',1)
p=p.replace('have finalTyped := seedFrame.trans registeredTyped','have finalTyped := frame.trans (seedFrame.trans registeredTyped)',1)
p=p.replace('⟨layout,tree,clock,env,successors,rfl', '⟨layout,tree,clock,env,current,rfl',1)
p=p.replace('    memory,?_,matching,call,?_⟩','    currentMemory,?_,currentMembers,call,?_⟩',1)
p=p.replace('using graphReads\n  · constructor','using currentReads\n  · constructor',1)
p=p.replace('reads.reverseData','currentSnapshot.reverseData')
p=p.replace('covered scope seed source target window stack visited startupTime windowLow windowHigh','covered scope seed calls source target window stack visited startupTime windowLow windowHigh')
(f/'SourceCallerRejectedOuterReads.lean').write_text(p)
