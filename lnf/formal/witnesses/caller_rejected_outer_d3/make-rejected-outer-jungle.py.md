import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');p=(f/'SourceCallerSeedOuterJungle.lean').read_text()
p=p.replace('SourceCallerSeedOuterReads','SourceCallerRejectedOuterReads')
p=p.replace('sourceRedSeqStateRegistration_seedOuterJungle','sourceRedSeqStateRegistration_rejectedCalls_currentOuterJungle').replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_rejectedCalls_currentOuterMemory')
p=p.replace('{origin initialized registered after : OwnedHeap}','{origin initialized registered seeded after : OwnedHeap}')
p=p.replace('(seed : SourceCallerSeedEdges label caller edges registered after)', '(seed : SourceCallerSeedEdges label caller edges registered seeded)\n    (calls : SourceRetainedRejectedCalls label caller root edges seeded after)')
p=p.replace('covered scope seed source target window stack visited startupTime windowLow windowHigh','covered scope seed calls source target window stack visited startupTime windowLow windowHigh')
needle='  have seeded := sourceCallerSeedEdges_snapshotReads payload seed'
replacement='''  have seededReads := sourceCallerSeedEdges_snapshotReads payload seed
  obtain ⟨graph,oldSuccessors,labelAddress,graphAddress,oldGraphReads,matching,seedMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [labelAddress] using calls
  obtain ⟨currentMemory,currentDomain,current,currentGraph,currentMatching,currentPayload⟩ :=
    sourceRetainedRejectedCalls_snapshotReads seedMemory different domain graphAddress oldGraphReads seededReads
      (by simpa only [labelAddress] using rootLabel) matching actual'''
assert needle in p;p=p.replace(needle,replacement,1).replace('seeded.intervalData','currentPayload.intervalData')
p=p.replace('on the seeded heap. No Configuration validity is asserted.', 'after actual chronological retained-endpoint rejected calls. Native row addresses\nmay change. No seeded-graph Configuration validity is asserted.')
(f/'SourceCallerRejectedOuterJungle.lean').write_text(p)
