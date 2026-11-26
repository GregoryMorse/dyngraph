import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
p=(f/'SourceCallerSeedNonAdoptingFields.lean').read_text()
p=p.replace('SourceCallerSeedOuterJungle','SourceCallerRejectedOuterJungle').replace('sourceRedSeqStateRegistration_seedNonAdopting_allFields','sourceRedSeqStateRegistration_rejectedCalls_nonAdopting_allFields').replace('sourceRedSeqStateRegistration_seedOuterJungle','sourceRedSeqStateRegistration_rejectedCalls_currentOuterJungle')
p=p.replace('{origin initialized registered after : OwnedHeap}', '{origin initialized registered seeded after : OwnedHeap}')
p=p.replace('(seed : SourceCallerSeedEdges label caller edges registered after)', '(seed : SourceCallerSeedEdges label caller edges registered seeded)\n    (calls : SourceRetainedRejectedCalls label caller root edges seeded after)')
p=p.replace('covered scope seed (some source)', 'covered scope seed calls (some source)')
p=p.replace('live caller tuple preserves every original object and its field observations.', 'live caller tuple after retained-endpoint rejected calls preserves every\noriginal object and its field observations. A retained non-tree full deletion\ncaller preserves all tree/clock payloads while updating the semantic graph.')
p=p.replace('import LNF.Reducible.SourceDfsLiteralCall', 'import LNF.Reducible.SourceDfsLiteralCall\nimport LNF.Reducible.SourceCallerRetainedNonTreeFields')
q=(f/'SourceCallerSeedRetainedDeletion.lean').read_text()
q=q[q.index('theorem '):q.index('\nend LNF.')]
q=q.replace('sourceRedSeqStateRegistration_seedRetainedDeletion_fields','sourceRedSeqStateRegistration_rejectedCalls_retainedDeletion_fields').replace('sourceRedSeqStateRegistration_seedOuterMemory','sourceRedSeqStateRegistration_rejectedCalls_currentOuterMemory')
q=q.replace('{origin initialized registered after : OwnedHeap}', '{origin initialized registered seeded after : OwnedHeap}')
q=q.replace('(seed : SourceCallerSeedEdges label caller edges registered after)', '(seed : SourceCallerSeedEdges label caller edges registered seeded)\n    (calls : SourceRetainedRejectedCalls label caller root edges seeded after)')
q=q.replace('covered scope seed (some source)', 'covered scope seed calls (some source)')
q=q.replace('seedReads,seedMatching,seedMemory,domain⟩', 'seedReads,seedMatching,seedMemory,seedDomain⟩')
needle='  have nonTree :'
insert='''  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actualCalls : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [graphLabel] using calls
  have domain := (sourceRetainedRejectedCalls_semanticGraphInputReads seedMemory different seedDomain
    graphDictionary seedReads (by simpa only [graphLabel] using rootLabel) seedMatching actualCalls).2.1
'''
q=q.replace(needle,insert+needle,1)
p=p.replace('\nend LNF.Reducible.DfsD3', '\n'+q+'\n\nend LNF.Reducible.DfsD3')
(f/'SourceCallerRejectedD3Fields.lean').write_text(p)
