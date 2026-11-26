module

import LNF.Reducible.SourceCallerRootSnapshotReads
public import LNF.Reducible.SourceCallerRegistrationSnapshot
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorRowDomains

public section

/-! Actual _red_seq_state followed by its guarded registration loop produces
six native snapshot fields and their key/frontier invariant. The constructor's
LNF and graph allocations preserve existing objects in literal source order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rootGraph_objects {before after : OwnedHeap} {root : Int}
    {dictionary cell : Nat} (run : SourceCallerRootGraphRun root dictionary cell before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceRedSeqStateRun_registrationSnapshotState {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceRedSeqStateRun layout root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live run)
  have coverage := sourceRedSeqStateRun_keyCoverage live run
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live run
  have virtual : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simp [readAttribute,typed,constructorAttributes,attributePut]
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨data,reads,invariant⟩ := sourceCallerInitDfsRootRun_snapshotReads live nonzero dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (rootGraph_objects successors)
        (existingObjects_trans (rootGraph_objects predecessors) (allocateOwned_existingObjects returnTuple)))
    exact ⟨data,dfsSnapshotReads_existingObjects reads frame,invariant,memory,coverage,virtual⟩

theorem sourceRedSeqStateRun_registerLoop_snapshotState {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (live : StorageLive origin) (rootNonzero : root ≠ 0)
    (init : SourceRedSeqStateRun layout root origin initialized)
    (nonzero : ∀ node, node ∈ nodes → node ≠ 0)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after) :
    ∃ data vertices,
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      SourceJointCallerMemory after layout ∧
      CallerRegistrationSnapshotCoverage after layout ∧
      (readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0)) ∧
      (∀ key, key ∈ vertices ↔ key = root ∨ key ∈ nodes) := by
  obtain ⟨data,reads,invariant,memory,coverage,virtual⟩ :=
    sourceRedSeqStateRun_registrationSnapshotState live rootNonzero init
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  obtain ⟨updated,vertices,nextReads,nextInvariant,nextCoverage,members⟩ :=
    sourceCallerInsertionRegisterLoop_snapshotState memory different reads invariant coverage virtual nonzero registration
  have nextRoot : readAttribute after.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer 0) := by
    simpa only [readAttribute,sourceCallerInsertionRegisterLoop_attributeFrame memory registration] using virtual
  exact ⟨updated,vertices,nextReads,nextInvariant,sourceCallerInsertionRegisterLoop_memory memory registration,
    nextCoverage,nextRoot,by intro key; simpa using members key⟩

end LNF.Reducible.DfsD3
