import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
s=(p/'SourceCallerSeedSnapshotReads.lean').read_text()
s=s[s.index('theorem sourceRedSeqStateRegistration_seedSnapshotGraphInputReads'):s.index('end LNF.Reducible.DfsD3')]
s=s.replace('sourceRedSeqStateRegistration_seedSnapshotGraphInputReads','sourceRedSeqStateRegistration_seedSnapshotConsistency')
s=s.replace('      ∀ node, ∃ childValues intervalValues,','      SnapshotChildParentConsistency data.children data.parents ∧\n      SnapshotUniqueChildLists data.children ∧\n      ∀ node, ∃ childValues intervalValues,')
s=s.replace('memory,coverage,virtual,members⟩','memory,coverage,virtual,members,consistent,unique⟩').replace('sourceRedSeqStateRun_registerLoop_snapshotState','sourceRedSeqStateRegistration_snapshotConsistency')
s=s.replace('seededMemory,domain,seededReads,invariant,exactScope,rows⟩','seededMemory,domain,seededReads,invariant,exactScope,consistent,unique,rows⟩')
(p/'SourceCallerSeedSnapshotConsistency.lean').write_text('''import LNF.Reducible.SourceCallerRegistrationConsistency
import LNF.Reducible.SourceCallerSeedSnapshotReads

/-! One caller layout: actual constructor, guarded registrations and paired seed
stages derive native row consistency/uniqueness and semantic row addresses.
This does not assert DFS Jungle validity for the seeded graph. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+s+'\nend LNF.Reducible.DfsD3\n')
