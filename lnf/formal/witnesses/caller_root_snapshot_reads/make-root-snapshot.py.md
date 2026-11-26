import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible')
header='''import LNF.Reducible.SourceCallerRootClockData
import LNF.Reducible.SourceDfsRegistrationSnapshotHistory
import LNF.Reducible.SourceCallerDfsTuple

/-! Six native fields and legal row/frontier invariants from actual
init_dfs_with_root before caller graph allocation. No AFTER read certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
s='theorem sourceCallerAddNodeDfs_snapshotReads'+(p/'SourceDfsRegistrationSnapshotStep.lean').read_text().split('theorem sourceAddNodeDfs_snapshotReads',1)[1].split('\nend LNF.',1)[0]
s=s.replace('reverse graph childCell','reverse childCell').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse')
s=s.replace('sourceAddNodeDfs_treeData','sourceCallerAddNodeDfs_treeData').replace('sourceAddNodeDfs_clockData','sourceCallerAddNodeDfs_clockData')
t='theorem sourceCallerAddNodeDfs_registrationSnapshotState'+(p/'SourceDfsRegistrationSnapshotHistory.lean').read_text().split('theorem sourceAddNodeDfs_registrationSnapshotState',1)[1].split('theorem sourceDfsRegistrationHistory_vertexSuffix',1)[0]
t=t.replace('reverse graph childCell','reverse childCell').replace('MaintainedBackendStorage before tree children intervals reverse graph','BackendStorageCore before tree children intervals reverse').replace('sourceAddNodeDfs_snapshotReads','sourceCallerAddNodeDfs_snapshotReads')
u='''
theorem dfsSnapshotReads_existingObjects {heap after : Heap}
    {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (frame : ExistingObjectFrame heap after) :
    DfsSnapshotReads after tree children intervals reverse data := by
  obtain ⟨attrs,order,typed⟩ := reads.treeTyped
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootRead,rootTyped⟩ := reads.rootsData
  exact ⟨⟨attrs,order,(frame _ _ typed).trans typed⟩,
    snapshotDictionaryLists_existingFrame reads.childrenData frame,
    reads.childKeysUnique, reads.childKeysComplete,
    ⟨parents,(existingObjects_attribute frame typed "pred").trans parentRead,
      (frame _ _ parentTyped).trans parentTyped⟩,
    ⟨roots,(existingObjects_attribute frame typed "root_succ").trans rootRead,
      (frame _ _ rootTyped).trans rootTyped⟩,
    snapshotLevelReads_frame typed reads.levelData frame,
    snapshotDictionaryLists_existingFrame reads.intervalData frame,
    reads.intervalKeysUnique, reads.intervalKeysComplete,
    (frame _ _ reads.reverseData).trans reads.reverseData⟩

theorem sourceCallerInitDfsTupleRun_snapshotReads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) :
    DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse initialDfsSnapshotPayload ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer 0) := by
  cases run with
  | initializeRun seed returnTuple =>
    have frame := allocateOwned_existingObjects returnTuple
    obtain ⟨order,typed⟩ := sourceInitDfs_attributes seed
    refine ⟨dfsSnapshotReads_existingObjects (sourceInitDfs_snapshotReads seed) frame, ?_⟩
    rw [existingObjects_attribute frame typed]
    simp [readAttribute,typed,constructorAttributes,attributePut]

theorem sourceCallerInitDfsRootRun_snapshotReads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationSnapshotState core initial.1
      initialDfsSnapshot_registrationInvariant nonzero (by simp) initial.2 addRoot
'''
(p/'SourceCallerRootSnapshotReads.lean').write_text(header+s+'\n'+t+'\n'+u+'\nend LNF.Reducible.DfsD3\n')
