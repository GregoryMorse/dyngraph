module

public import LNF.Reducible.SourceDfsRegistrationSnapshotHistory
import LNF.Reducible.SourceDfsSnapshotRegistrationRestore

public section

/-! Default construction, actual fresh registration history, next capture,
subsequent actual registrations and six-part restore. Native contents and row
references follow from executed operations, with no intermediate certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDfsRegistrationHistory_maintained {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  induction history with
  | done => exact storage
  | add call tail ih => exact ih (sourceAddNodeDfs_maintained storage call)

theorem sourceInitDfs_registration_nextSnapshotRestore_rowDomain
    {heap : Heap} {constructed current captured probed after : OwnedHeap}
    {layout : TreeConstructorLayout} {graph cell intervals reverse tuple childTemporary intervalTemporary : Nat}
    {vertices final : List Int} {snapshot : DfsRestoreInputs}
    (native : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse constructed [] current vertices)
    (distinct : vertices.Nodup) (nonzero : 0 ∉ vertices)
    (capture : SourceDfsSnapshotRun layout.tree layout.successors intervals reverse current snapshot tuple captured)
    (registrations : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse captured vertices probed final)
    (restore : SourceDfsRestoreRun layout.tree layout.successors intervals reverse snapshot childTemporary intervalTemporary probed after) :
    ∃ data,
      DfsSnapshotReads current.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      DfsSnapshotContents captured.heap snapshot data ∧
      captured.heap tuple = some (.array (snapshotTupleValues snapshot)) ∧
      DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      (∀ key : Int,
        (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
        (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices)) ∧
      (∀ key, key = 0 ∨ key ∈ vertices → ∃ row values,
        readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference row) ∧
        after.heap row = some (.array values) ∧ data.children key = some values) ∧
      (∀ key, key = 0 ∨ key ∈ vertices → ∃ row values,
        readSubscript after.heap (.reference intervals) (.integer key) = some (.reference row) ∧
        after.heap row = some (.array values) ∧ data.intervals key = some values) := by
  obtain ⟨data, reads, invariant⟩ := sourceInitDfs_registrationSnapshotReads native seed history distinct nonzero
  have storage := sourceDfsRegistrationHistory_maintained (sourceInitDfs_maintained native seed) history
  obtain ⟨restored, domains, childrenRows, intervalRows⟩ :=
    sourceDfsSnapshot_registrationRestore_rowDomain storage reads capture registrations restore
  refine ⟨data, reads, invariant, sourceDfsSnapshot_contents reads capture,
    sourceDfsSnapshot_tupleContents capture, restored, ?_, ?_, ?_⟩
  · intro key
    exact ⟨(domains key).1.trans (invariant.childDomain key),
      (domains key).2.trans (invariant.intervalDomain key)⟩
  · exact fun key member => childrenRows key ((invariant.childDomain key).mpr member)
  · exact fun key member => intervalRows key ((invariant.intervalDomain key).mpr member)

end LNF.Reducible.DfsD3
