import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');p=(f/'SourceCallerRejectedOuterReads.lean').read_text()
p=p.replace('import LNF.Reducible.SourceCallerRejectedSnapshotHistory','import LNF.Reducible.SourceCallerRetainedMixedHistory')
a=p.index('theorem sourceRetainedRejectedCalls_attributeFrame');b=p.index('theorem sourceRedSeqStateRegistration_rejectedCalls_currentOuterReads',a);p=p[:a]+p[b:]
p=p.replace('sourceRedSeqStateRegistration_rejectedCalls_currentOuter','sourceRedSeqStateRegistration_mixedCalls_currentOuter').replace('{V : Type u}','{V : Type} [DecidableEq V]')
p=p.replace('{edges : List (V × V)}','{edges final : List (V × V)}')
p=p.replace('(calls : SourceRetainedRejectedCalls label caller root edges seeded after)', '(calls : SourceRetainedMixedCalls label caller root registrationSourceParent edges seeded final after)')
p=p.replace('some b ∈ successors (some a) ↔ (a,b) ∈ edges','some b ∈ successors (some a) ↔ (a,b) ∈ final')
a=p.index('  have actual : SourceRetainedRejectedCalls');b=p.index('  have coverage :',a)
p=p[:a]+'''  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have initialMemory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registrationFrame := sourceCallerInsertionRegisterLoop_attributeFrame initialMemory registration
  have registeredTyped := registrationFrame.trans typed
  have seedFrame := sourceCallerSeedEdges_attributeObject registeredTyped seed
  have seededTyped := seedFrame.trans registeredTyped
  have field : readAttribute seeded.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors) := by
    simp [readAttribute,seededTyped,constructorAttributes,attributePut]
  have hierarchyValues : SnapshotHierarchyValues data graph.label
      (⟨registrationSourceParent,children⟩ : HybridTree (Option V)) := by
    constructor
    · simpa only [labelSame] using childRows
    · intro node
      obtain ⟨parent,parentOrder,parentField,parentTyped,parentValues,rootNil,nilOnlyRoot⟩ := oldParentReads
      simpa only [readSubscript,parentTyped,labelSame] using parentValues node
  have actual : SourceRetainedMixedCalls graph.label caller root registrationSourceParent edges seeded final after := by
    simpa only [labelSame] using calls
  obtain ⟨currentMemory,currentDomain,frame,currentSnapshot,current,currentReads,currentMembers⟩ :=
    sourceRetainedMixedCalls_snapshotGraphReads memory different domain address graphReads field reads hierarchyValues
      (by simpa only [labelSame] using rootLabel) matching actual
'''+p[b:]
# Replace duplicate construction frame proof with the already derived final frame.
a=p.index('  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init',p.index('  have bindings :'))
b=p.index('  have childField :',a)
p=p[:a]+'  have finalTyped := frame.trans seededTyped\n'+p[b:]
p=p.replace('All17 current observations after actual retained-endpoint rejected-call\nhistories.', 'All17 current observations after actual mixed rejected insertion and\nretained non-tree deletion histories with changing semantic edge lists.')
(f/'SourceCallerMixedOuterReads.lean').write_text(p)
