from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfRebuildCounters.lean').read_text()
helpers=s[s.index('private theorem suffix_allocations'):s.index('private theorem assign_set')]
# Existing private allocation/role/core lemmas reused verbatim under a new module.
head='''import LNF.Reducible.SourceUfRebuildNormal
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot
import LNF.Reducible.SourceCallerRootSnapshotReads

/-! The actual normal sweep and counter suffix preserve native DFS snapshot
    data. Ordinary BEFORE storage/reads and private receiver ownership only. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
body='''private theorem assign_reads {before after : OwnedHeap}
    {self token tree children intervals reverse : Nat} {name : String} {value : Value}
    {data : DfsSnapshotPayload}
    (core : BackendStorageCore before tree children intervals reverse)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    BackendStorageCore after tree children intervals reverse ∧
    after.owners self = some (.privateStorage token) ∧
    DfsSnapshotReads after.heap tree children intervals reverse data := by
  have frame := assign_roleFrame owned run
  have owners := ownedTreeAttributeAssign_owners run
  have trees : OwnedTreeFrame before after := by
    have result := ownedTreeFrame_ofRole (by rfl) frame
    simpa only [← owners] using result
  have clocks : CallerClockPayloadFrame before after := by
    intro address role owner member
    have distinct : role ≠ .privateStorage token := by
      intro equal
      subst role
      exact member
    exact ⟨frame address role owner distinct,by rw [owners]⟩
  exact ⟨assign_core core owned run,by simpa only [owners] using owned,
    dfsSnapshotReads_treeClockFrames core reads trees clocks⟩

theorem sourceUfRebuild_sweepSnapshotReads {before after : OwnedHeap}
    {self pred tree children intervals reverse succ parents types lp forest tuple token : Nat}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    DfsSnapshotReads after.heap tree children intervals reverse data := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have memory := (sourceUfSweep_returnMemory storage.core.live sweep).1
    have returned := sourceLnfPrivateMemory_callerStorage storage memory
    have original := dfsSnapshotReads_existingObjects reads memory.objects
    have first := assign_reads returned.core (memory.owners _ _ owned) original lpWrite
    have second := assign_reads first.1 first.2.1 first.2.2 parentWrite
    exact (assign_reads second.1 second.2.1 second.2.2 typeWrite).2.2

theorem sourceUfRebuild_counterSuffixSnapshotReads {before after : OwnedHeap}
    {self counter counts token tree children intervals reverse succ pred : Nat}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceUfRebuildCounterSuffixRun self counter counts before after) :
    DfsSnapshotReads after.heap tree children intervals reverse data := by
  cases run with
  | suffix typeRead valuesRead counterCall selfGet redGet irrGet listCall countsWrite workWrite sizeRead sizeWrite rebuildsRead rebuildsWrite =>
    have memory := suffix_allocations (sourceOfflinePrivateMemory_start storage.core.live) counterCall listCall
    have listed := sourceLnfPrivateMemory_callerStorage storage memory
    have original := dfsSnapshotReads_existingObjects reads memory.objects
    have first := assign_reads listed.core (memory.owners _ _ owned) original countsWrite
    have second := assign_reads first.1 first.2.1 first.2.2 workWrite
    have third := assign_reads second.1 second.2.1 second.2.2 sizeWrite
    exact (assign_reads third.1 third.2.1 third.2.2 rebuildsWrite).2.2

theorem sourceUfRebuild_sweepCounterSnapshotReads {before swept after : OwnedHeap}
    {self pred tree children intervals reverse succ parents types lp forest tuple counter counts token : Nat}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (owned : before.owners self = some (.privateStorage token))
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter counts swept after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧
    after.owners self = some (.privateStorage token) ∧
    DfsSnapshotReads after.heap tree children intervals reverse data := by
  have sweptStorage := sourceUfRebuild_sweepStorage storage owned sweep
  have sweptReads := sourceUfRebuild_sweepSnapshotReads storage owned reads sweep
  have finalStorage := sourceUfRebuild_counterSuffixStorage sweptStorage.1 sweptStorage.2 suffix
  exact ⟨finalStorage.1,finalStorage.2,
    sourceUfRebuild_counterSuffixSnapshotReads sweptStorage.1 sweptStorage.2 sweptReads suffix⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfRebuildSweepSnapshot.lean').write_text(head+helpers+body)
