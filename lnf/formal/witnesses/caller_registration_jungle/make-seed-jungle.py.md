import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerSeedOuterReads.lean').read_text()
start=s.index('theorem sourceRedSeqStateRegistration_seedOuterMemory')
head=s[start:s.index(' := by',start)]
head=head.replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_seedOuterJungle')
head+=''' ∧
      ∃ jungle : Jungle V, tree.parent = jungleSourceParent jungle ∧
        clock.pre = jungle.pre ∧ clock.post = jungle.post'''
body=''' := by
  obtain ⟨data,vertices,jungle,reverse,payload,invariant,registeredMemory,exactScope,parent,intervalRows,reverseRows,parentRows⟩ :=
    sourceRedSeqStateRegistration_jungle live init registration label injective virtualLabel rootLabel covered scope
  have seeded := sourceCallerSeedEdges_snapshotReads payload seed
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩ :=
    sourceRedSeqStateRegistration_seedOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed source target window stack visited startupTime windowLow windowHigh
  have clockRows : ∀ node, data.intervals (label node) =
      some [.integer (clock.pre node),.integer (clock.post node)] := by
    intro node
    have entry : snapshotStoredEntries after.heap caller.intervals (label node) =
        some (.reference (layout.intervalCell node)) := by
      simpa only [readSubscript,intAddress,labelSame,seeded.intervalData.typed] using reads.intervalCells node
    obtain ⟨cell,values,reference,typed,dataRead⟩ := seeded.intervalData.cells _ _ entry
    have cellEq := Value.reference.inj reference
    rw [← cellEq] at typed
    have valuesEq := Object.array.inj (Option.some.inj (typed.symm.trans (reads.intervalValues node)))
    simpa only [valuesEq] using dataRead
  have clocks : clock.pre = jungle.pre ∧ clock.post = jungle.post := by
    constructor
    · funext node
      have same := Option.some.inj ((clockRows node).symm.trans (intervalRows node))
      exact Int.ofNat.inj (Value.integer.inj (List.cons.inj same).1)
    · funext node
      have same := Option.some.inj ((clockRows node).symm.trans (intervalRows node))
      exact Int.ofNat.inj (Value.integer.inj (List.cons.inj (List.cons.inj same).2).1)
  have parents : tree.parent = jungleSourceParent jungle := by
    rw [parentSame]
    funext node
    cases node <;> simp [registrationSourceParent,jungleSourceParent,parent]
  exact ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer,jungle,parents,clocks⟩
'''
(p/'SourceCallerSeedOuterJungle.lean').write_text('import LNF.Reducible.SourceRegistrationJungle\nimport LNF.Reducible.SourceCallerSeedOuterReads\n\n/-! Live caller Jungle correspondence, derived from constructor/registration and\nactual native rows on the seeded heap. No Configuration validity is asserted. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\nuniverse u\n\n'+head+body+'\nend LNF.Reducible.DfsD3\n')
