import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible');old=(p/'SourceCallerSeedRetainedDeletion.lean').read_text();header=old[old.index('theorem '):old.index('    ∃ layout')]
args='live init registration label injective virtualLabel rootLabel covered scope seed source target window stack visited startupTime windowLow windowHigh'
head='''import LNF.Reducible.SourceCallerSeedRetainedDeletion
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceDfsSnapshotRegistrationRestore

/-! Actual constructed caller, full retained non-tree deletion, next snapshot,
native registration probe and six-part restore. No desired AFTER observations,
saved-content certificate or SourceOuterMemory premise. This is not yet a
complete shared rejection/graph rollback caller proof. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
result='''    ∃ successors : Option V → List (Option V), ∃ data vertices,
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      DfsSnapshotReads after.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
'''
s=head+header.replace('sourceRedSeqStateRegistration_seedRetainedDeletion_fields','sourceRedSeqStateRegistration_retainedDeletion_snapshotReads')+result+'''      (SurvivingSemanticIncidence successors root source target →
        ∀ capture current, SourceRedSeqDeletionRun caller capture 1
          (label (some source)) (label (some target)) after current (.returned true) →
        SourceJointCallerMemory current caller ∧
          DfsSnapshotReads current.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data) := by
  obtain ⟨layout,tree,successors,labelSame,treeAddress,parentSame,matching,preserve⟩ :=
    sourceRedSeqStateRegistration_seedRetainedDeletion_fields '''+args+'''
  obtain ⟨graph,otherGraph,data,vertices,childCell,intervalCell,graphLabel,graphAddress,graphReads,
    otherMatching,memory,domain,reads,invariant,exactScope,rows⟩ :=
    sourceRedSeqStateRegistration_seedSnapshotGraphInputReads live init registration label injective
      virtualLabel rootLabel covered scope seed
  refine ⟨successors,data,vertices,matching,invariant,exactScope,reads,?_⟩
  intro incidence capture current run
  have result := preserve incidence capture current run
  exact ⟨result.1,dfsSnapshotReads_treeClockFrames memory.storage.core reads
    result.2.2.2.1 result.2.2.2.2.1⟩

'''
s+=header.replace('sourceRedSeqStateRegistration_seedRetainedDeletion_fields','sourceRedSeqStateRegistration_retainedDeletion_snapshotRestore_rowDomain')+result+'''      (SurvivingSemanticIncidence successors root source target →
        ∀ (closure : SourceLnfClosureCapture) (current captured probed restored : OwnedHeap)
            (snapshot : DfsRestoreInputs) (tuple childTemporary intervalTemporary : Nat)
            (final : List Int),
          SourceRedSeqDeletionRun caller closure 1 (label (some source)) (label (some target))
            after current (.returned true) →
          SourceDfsSnapshotRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse
            current snapshot tuple captured →
          SourceDfsRegistrationHistory caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse
            captured vertices probed final →
          SourceDfsRestoreRun caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse
            snapshot childTemporary intervalTemporary probed restored →
          DfsSnapshotReads current.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
          DfsSnapshotContents captured.heap snapshot data ∧
          captured.heap tuple = some (.array (snapshotTupleValues snapshot)) ∧
          DfsSnapshotReads restored.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data ∧
          (∀ key : Int,
            (readSubscript restored.heap (.reference caller.dfs.successors) (.integer key) ≠ none ↔
              key = 0 ∨ key ∈ vertices) ∧
            (readSubscript restored.heap (.reference caller.intervals) (.integer key) ≠ none ↔
              key = 0 ∨ key ∈ vertices)) ∧
          (∀ key, key = 0 ∨ key ∈ vertices → ∃ cell values,
            readSubscript restored.heap (.reference caller.dfs.successors) (.integer key) = some (.reference cell) ∧
            restored.heap cell = some (.array values) ∧ data.children key = some values) ∧
          (∀ key, key = 0 ∨ key ∈ vertices → ∃ cell values,
            readSubscript restored.heap (.reference caller.intervals) (.integer key) = some (.reference cell) ∧
            restored.heap cell = some (.array values) ∧ data.intervals key = some values)) := by
  obtain ⟨successors,data,vertices,matching,invariant,exactScope,reads,preserve⟩ :=
    sourceRedSeqStateRegistration_retainedDeletion_snapshotReads '''+args+'''
  refine ⟨successors,data,vertices,matching,invariant,exactScope,reads,?_⟩
  intro incidence closure current captured probed restored snapshot tuple childTemporary intervalTemporary final
    run capture registrations restore
  have currentResult := preserve incidence closure current run
  have storage := callerGraphStorage_successors currentResult.1.storage
  obtain ⟨restoredReads,domains,childRows,intervalRows⟩ :=
    sourceDfsSnapshot_registrationRestore_rowDomain storage currentResult.2 capture registrations restore
  refine ⟨currentResult.2,sourceDfsSnapshot_contents currentResult.2 capture,
    sourceDfsSnapshot_tupleContents capture,restoredReads,?_,?_,?_⟩
  · intro key
    exact ⟨(domains key).1.trans (invariant.childDomain key),
      (domains key).2.trans (invariant.intervalDomain key)⟩
  · exact fun key member => childRows key ((invariant.childDomain key).mpr member)
  · exact fun key member => intervalRows key ((invariant.intervalDomain key).mpr member)

end LNF.Reducible.DfsD3
'''
(p/'SourceCallerRetainedDeletionSnapshot.lean').write_text(s)
