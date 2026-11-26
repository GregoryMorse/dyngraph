import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');p=(f/'SourceCallerRejectedOuterJungle.lean').read_text()
p=p.replace('import LNF.Reducible.SourceCallerRejectedOuterReads','import LNF.Reducible.SourceCallerMixedOuterReads\nimport LNF.Reducible.SourceCallerSeedOuterReads')
p=p.replace('sourceRedSeqStateRegistration_rejectedCalls_currentOuter','sourceRedSeqStateRegistration_mixedCalls_currentOuter')
p=p.replace('{V : Type u}','{V : Type} [DecidableEq V]').replace('{edges : List (V × V)}','{edges final : List (V × V)}')
p=p.replace('(calls : SourceRetainedRejectedCalls label caller root edges seeded after)', '(calls : SourceRetainedMixedCalls label caller root registrationSourceParent edges seeded final after)')
p=p.replace('some b ∈ successors (some a) ↔ (a,b) ∈ edges','some b ∈ successors (some a) ↔ (a,b) ∈ final')
a=p.index('  have actual : SourceRetainedRejectedCalls');b=p.index('  obtain ⟨layout,tree,clock,env,successors,',a)
p=p[:a]+'''  obtain ⟨oldLayout,oldTree,oldClock,oldEnv,oldSuccessors,oldLabel,oldTreeAddress,oldChildAddress,
    oldIntervalAddress,oldReverseAddress,oldGraphAddress,oldWindow,oldStack,oldVisited,oldParent,
    oldTime,oldLow,oldHigh,oldMemory,oldGraph,oldMatching,oldCall,oldReads,oldOuter⟩ :=
    sourceRedSeqStateRegistration_seedOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed source target window stack visited startupTime windowLow windowHigh
  have actual : SourceRetainedMixedCalls oldLayout.children.label caller root oldTree.parent edges seeded final after := by
    simpa only [oldLabel,oldParent] using calls
  have currentState := sourceRetainedMixedCalls_fromHierarchy oldMemory different domain oldTreeAddress
    oldChildAddress oldGraphAddress oldOuter.hierarchy.hierarchy oldGraph seededReads
    (by simpa only [oldLabel] using rootLabel) oldMatching actual
  have currentPayload := currentState.2.2.2.1
'''+p[b:]
p=p.replace('after actual chronological retained-endpoint rejected calls.', 'after actual chronological mixed retained calls with changing graph edges.')
(f/'SourceCallerMixedOuterJungle.lean').write_text(p)
