import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
core=(p/'SourceCallerRootSnapshotReads.lean').read_text()
start=core.index('theorem sourceCallerAddNodeDfs_registrationSnapshotState')
end=core.index('theorem dfsSnapshotReads_existingObjects')
s=core[start:end].strip()
s=s.replace('sourceCallerAddNodeDfs_registrationSnapshotState','sourceCallerAddNodeDfs_registrationSnapshotConsistency')
s=s.replace('    (nonzero : node ≠ 0)', '    (consistent : SnapshotChildParentConsistency data.children data.parents)\n    (unique : SnapshotUniqueChildLists data.children)\n    (nonzero : node ≠ 0)')
s=s.replace('DfsRegistrationSnapshotInvariant updated (node :: vertices) := by','DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧\n      SnapshotChildParentConsistency updated.children updated.parents ∧\n      SnapshotUniqueChildLists updated.children := by')
old='''  refine ⟨registeredDfsSnapshotPayload data node 0 1 ending rootValues, step.1,
    ⟨rfl, step.2.1, step.2.2, ?_, ?_, ?_, ?_⟩⟩'''
assert old in s
before,proof=s.split(old)
s=before+'''  refine ⟨registeredDfsSnapshotPayload data node 0 1 ending rootValues, step.1, ?_, ?_, ?_⟩
  · refine ⟨rfl, step.2.1, step.2.2, ?_, ?_, ?_, ?_⟩
'''+''.join('  '+line+'\n' for line in proof.strip('\n').splitlines())+'''  · exact snapshotChildParentConsistency_freshNode consistent parentAbsent childAbsent childRoot
  · exact snapshotUniqueChildLists_freshNode consistent unique parentAbsent childAbsent childRoot
'''
initial='''theorem initialDfsSnapshot_snapshotConsistency :
    SnapshotChildParentConsistency initialDfsSnapshotPayload.children initialDfsSnapshotPayload.parents ∧
      SnapshotUniqueChildLists initialDfsSnapshotPayload.children := by
  constructor
  · intro source values row target member
    by_cases zero : source = 0
    · have empty : values = [] := by simpa [initialDfsSnapshotPayload,zero] using row.symm
      subst values
      cases member
    · simp [initialDfsSnapshotPayload,zero] at row
  · intro source values row
    by_cases zero : source = 0
    · have empty : values = [] := by simpa [initialDfsSnapshotPayload,zero] using row.symm
      subst values
      simp
    · simp [initialDfsSnapshotPayload,zero] at row

'''
root=core[core.index('theorem sourceCallerInitDfsRootRun_snapshotReads'):core.index('end LNF.Reducible.DfsD3')]
root=root.replace('sourceCallerInitDfsRootRun_snapshotReads','sourceCallerInitDfsRootRun_snapshotConsistency').replace('DfsRegistrationSnapshotInvariant data [root] := by','DfsRegistrationSnapshotInvariant data [root] ∧\n      SnapshotChildParentConsistency data.children data.parents ∧\n      SnapshotUniqueChildLists data.children := by')
root=root.replace('sourceCallerAddNodeDfs_registrationSnapshotState','sourceCallerAddNodeDfs_registrationSnapshotConsistency').replace('initialDfsSnapshot_registrationInvariant nonzero','initialDfsSnapshot_registrationInvariant initialDfsSnapshot_snapshotConsistency.1\n      initialDfsSnapshot_snapshotConsistency.2 nonzero')
c=(p/'SourceCallerRegistrationSnapshot.lean').read_text()
step=c[c.index('theorem sourceCallerInsertionRegisterRun_snapshotState'):c.index('theorem callerRegistrationSnapshot_graphMembership')]
step=step.replace('sourceCallerInsertionRegisterRun_snapshotState','sourceCallerInsertionRegisterRun_snapshotConsistency')
step=step.replace('    (nonzero : node ≠ 0)','    (consistent : SnapshotChildParentConsistency data.children data.parents)\n    (unique : SnapshotUniqueChildLists data.children)\n    (nonzero : node ≠ 0)')
step=step.replace('DfsRegistrationSnapshotInvariant updated (node :: vertices) := by','DfsRegistrationSnapshotInvariant updated (node :: vertices) ∧\n      SnapshotChildParentConsistency updated.children updated.parents ∧\n      SnapshotUniqueChildLists updated.children := by')
step=step.replace('⟨updated, dfsReads, nextInvariant⟩','⟨updated, dfsReads, nextInvariant, nextConsistent, nextUnique⟩').replace('sourceAddNodeDfs_registrationSnapshotState','sourceCallerAddNodeDfs_registrationSnapshotConsistency').replace('(callerGraphStorage_successors second.storage) secondReads invariant nonzero','second.storage.core secondReads invariant consistent unique nonzero').replace('nextInvariant⟩','nextInvariant, nextConsistent, nextUnique⟩')
loop=c[c.index('theorem sourceCallerInsertionRegisterLoop_snapshotState'):c.index('end LNF.Reducible.DfsD3')]
loop=loop.replace('sourceCallerInsertionRegisterLoop_snapshotState','sourceCallerInsertionRegisterLoop_snapshotConsistency').replace('sourceCallerInsertionRegisterRun_snapshotState','sourceCallerInsertionRegisterRun_snapshotConsistency')
loop=loop.replace('    (coverage : CallerRegistrationSnapshotCoverage before layout)','    (consistent : SnapshotChildParentConsistency data.children data.parents)\n    (unique : SnapshotUniqueChildLists data.children)\n    (coverage : CallerRegistrationSnapshotCoverage before layout)')
loop=loop.replace('(∀ key, key ∈ final ↔ key ∈ vertices ∨ key ∈ nodes) := by','(∀ key, key ∈ final ↔ key ∈ vertices ∨ key ∈ nodes) ∧\n      SnapshotChildParentConsistency updated.children updated.parents ∧\n      SnapshotUniqueChildLists updated.children := by')
loop=loop.replace('coverage, by simp⟩','coverage, by simp, consistent, unique⟩')
loop=loop.replace('nextCoverage, members⟩','nextCoverage, members, nextConsistent, nextUnique⟩')
loop=loop.replace('ih memory reads invariant coverage','ih memory reads invariant consistent unique coverage')
loop=loop.replace('nextInvariant, nextCoverage, ?_⟩','nextInvariant, nextCoverage, ?_, nextConsistent, nextUnique⟩')
loop=loop.replace('⟨nextData, nextReads, nextInvariant⟩','⟨nextData, nextReads, nextInvariant, nextConsistent, nextUnique⟩')
loop=loop.replace('memory reads invariant nodeNonzero','memory reads invariant consistent unique nodeNonzero')
loop=loop.replace('lastCoverage, members⟩','lastCoverage, members, lastConsistent, lastUnique⟩')
loop=loop.replace('ih nextMemory nextReads nextInvariant nextCoverage','ih nextMemory nextReads nextInvariant nextConsistent nextUnique nextCoverage')
loop=loop.replace('lastInvariant, lastCoverage, ?_⟩','lastInvariant, lastCoverage, ?_, lastConsistent, lastUnique⟩')
constructor=(p/'SourceCallerConstructorSnapshot.lean').read_text()
constructor=constructor[constructor.index('private theorem rootGraph_objects'):constructor.index('end LNF.Reducible.DfsD3')]
constructor=constructor.replace('sourceRedSeqStateRun_registrationSnapshotState','sourceRedSeqStateRun_registrationSnapshotConsistency').replace('sourceCallerInitDfsRootRun_snapshotReads','sourceCallerInitDfsRootRun_snapshotConsistency').replace('sourceRedSeqStateRun_registerLoop_snapshotState','sourceRedSeqStateRegistration_snapshotConsistency').replace('sourceCallerInsertionRegisterLoop_snapshotState','sourceCallerInsertionRegisterLoop_snapshotConsistency')
constructor=constructor.replace('"virtual_root" = some (.integer 0) := by\n  have memory','"virtual_root" = some (.integer 0) ∧\n      SnapshotChildParentConsistency data.children data.parents ∧\n      SnapshotUniqueChildLists data.children := by\n  have memory',1)
constructor=constructor.replace('⟨data,reads,invariant⟩','⟨data,reads,invariant,consistent,unique⟩').replace('invariant,memory,coverage,virtual⟩','invariant,memory,coverage,virtual,consistent,unique⟩')
constructor=constructor.replace('(∀ key, key ∈ vertices ↔ key = root ∨ key ∈ nodes) := by','(∀ key, key ∈ vertices ↔ key = root ∨ key ∈ nodes) ∧\n      SnapshotChildParentConsistency data.children data.parents ∧\n      SnapshotUniqueChildLists data.children := by')
constructor=constructor.replace('⟨data,reads,invariant,memory,coverage,virtual⟩','⟨data,reads,invariant,memory,coverage,virtual,consistent,unique⟩')
constructor=constructor.replace('nextCoverage,members⟩','nextCoverage,members,nextConsistent,nextUnique⟩').replace('memory different reads invariant coverage','memory different reads invariant consistent unique coverage')
constructor=constructor.replace('nextCoverage,nextRoot,by intro key; simpa using members key⟩','nextCoverage,nextRoot,(by intro key; simpa using members key),nextConsistent,nextUnique⟩')
header='''import LNF.Reducible.SourceCallerConstructorSnapshot
import LNF.Reducible.SourceTreeNodeConsistency

/-! Native consistency and unique child rows derive from actual construction and
its guarded registration history. This is not semantic Jungle or clock validity. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
(p/'SourceCallerRegistrationConsistency.lean').write_text(header+initial+s+'\n'+root+'\n'+step+loop+'\n'+constructor+'\nend LNF.Reducible.DfsD3\n')
