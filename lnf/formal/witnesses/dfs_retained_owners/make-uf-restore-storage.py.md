import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryCallRestoreRows.lean').read_text()
a=s.index('private theorem caller_snapshotFrame');b=s.index('theorem sourceUfDryCall_restorePrefix_savedRowFrames',a)
p=s[a:b].replace('caller_snapshotFrame','caller_storage')
x=p.index(' :\n    SnapshotPayloadFrame captured probed');y=p.index(' := by',x)
p=p[:x]+''' :
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      (∀ address role, captured.owners address = some role → probed.owners address = some role)'''+p[y:]
p=p.replace('GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered','GraphCellRegistry registered predecessors ∧\n      (∀ address role, captured.owners address = some role → registered.owners address = some role)')
p=p.replace('actual.2.2.2.2.1⟩','actual.2.2.2.1⟩')
x=p.index('  exact ⟨snapshotPayloadFrame_trans')
p=p[:x]+'''  refine ⟨actual.1, ?_⟩
  intro address role owned
  have atRegistered := reg.2.2 address role owned
  have atInserted : inserted.owners address = some role := by
    simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
  exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs address role atInserted

'''
a=s.index('theorem sourceUfDryCall_restorePrefix_savedRowFrames');b=s.index(' :\n    after.heap saved.childRows',a)
q=s[a:b].replace('sourceUfDryCall_restorePrefix_savedRowFrames','sourceUfDryCall_restorePrefix_storage')
q+=''' :
    StorageLive after ∧ TreeFieldRegistry after targets.tree ∧
      (∀ address role, captured.owners address = some role → after.owners address = some role) := by
  have caller := caller_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have probe := sourceUfDryCall_storage caller.1.core.live caller.1.core.fields dry
  have scalar := sourceUfPrefix_scalarWrites prefixRun
  refine ⟨sourceUfScalarWrites_live probe.1 scalar,
    sourceUfScalarWrites_treeRegistry probe.2.1 scalar, ?_⟩
  intro address role owned
  have atProbe := caller.2 address role owned
  have atDry := probe.2.2 address role atProbe
  simpa only [sourceUfScalarWrites_owners scalar] using atDry

'''
(f/'SourceUfDryCallRestoreStorage.lean').write_text('''import LNF.Reducible.SourceDfsRetainedOwners

/-! Current registry and retained captured owner roles through the actual UF
    caller prefix, with all intermediate storage derived from source runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+p+q+'end LNF.Reducible.DfsD3\n')
