from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceCallerD3ConstructedOuterReads.lean').read_text()
s=s.replace('import LNF.Reducible.SourceCallerD3CurrentOuterReads','import LNF.Reducible.SourceCallerRetainedD3JungleGuards\nimport LNF.Reducible.SourceCallerSeedOuterJungle')
s=s.replace('sourceRedSeqStateRegistration_d3Calls_currentOuterMemory','sourceRedSeqStateRegistration_d3Calls_currentJungleGuards')
s=s.replace('(source target : Option V)', '(source target : V)')
s=s.replace('none source target','none (some source) (some target)').replace('(label source) (label target)', '(label (some source)) (label (some target))')
s=s.replace('SourceOuterMemory layout none (some source) (some target) successors after env tree clock := by', '''SourceOuterMemory layout none (some source) (some target) successors after env tree clock ∧
      ∃ jungle : LNF.Jungle V, tree.parent = jungleSourceParent jungle ∧
        clock.pre = jungle.pre ∧ clock.post = jungle.post ∧
        SourceD3JungleGuards layout source target successors after env tree clock jungle := by''')
s=s.replace('oldMemory,oldGraph,oldMatching,oldCall,oldReads,oldOuter⟩', 'oldMemory,oldGraph,oldMatching,oldCall,oldReads,oldOuter,jungle,parents,pre,post⟩')
s=s.replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_seedOuterJungle').replace('scope seed source target window','scope seed (some source) (some target) window')
anchor='  have currentOperands := '
pos=s.index(anchor)
s=s[:pos]+'''  obtain ⟨guardChildCell,guardIntervalCell,guardGraph,guardGraphReads,guardMatching,guardOuter,guards⟩ :=
    sourceRetainedD3Calls_currentJungleGuards oldMemory different domain treeAddress childAddress
      intAddress revAddress graphAddress oldGraph oldReads reads
      (fun _ => (sourceRedSeqStateRegistration_levelTyped live init registration seed).1)
      (by simpa only [labelAddress] using rootLabel) oldMatching actual parents pre post
'''+s[pos:]
# Avoid two unrelated existential row relocations: use the guard theorem witness for all final reads.
s=s.replace('relocatedOuterLayout layout childCell intervalCell,tree,clock,env,current,','relocatedOuterLayout layout guardChildCell guardIntervalCell,tree,clock,env,guardGraph,')
s=s.replace('result.1,?_,currentMatching,call,currentReads,currentOuter⟩','result.1,guardGraphReads,guardMatching,call,?_,guardOuter,jungle,parents,pre,post,guards⟩')
s=s.replace('  exact currentGraph','''  exact ⟨guardOuter.hierarchy.hierarchy.children.fieldRead,guardOuter.hierarchy.hierarchy.children.cellRead,
    guardOuter.hierarchy.hierarchy.children.arrays,guardOuter.hierarchy.hierarchy.parentField,
    guardOuter.hierarchy.hierarchy.parentReads,guardOuter.hierarchy.parentTyped,guardOuter.hierarchy.consistent,
    guardOuter.hierarchy.unique,guardOuter.hierarchy.rootNil,guardOuter.hierarchy.levelTyped,
    guardOuter.events.cellRead,guardOuter.events.cells,guardOuter.events.reverseTyped,guardOuter.events.reverseRead,
    guardOuter.rootRead,guardOuter.nilOnlyRoot,guardOuter.bindings⟩''')
(f/'SourceCallerSeededRetainedD3Jungle.lean').write_text(s)
