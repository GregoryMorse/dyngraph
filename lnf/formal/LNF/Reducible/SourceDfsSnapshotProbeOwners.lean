module

public import LNF.Reducible.SourceDfsRestoreRegions

public section

/-! Actual insertion/deletion probes transport the source-allocated saved
    REFERENCE owners. This is not payload protection: that remaining clause
    must be proved from actual writes, not assumed from owner equality. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

structure SnapshotReferenceOwners (owners : StorageOwners) (snapshot : DfsRestoreInputs) : Prop where
  children : owners snapshot.children = some restoreTemporaryRole
  parents : owners snapshot.parents = some (.privateStorage 30)
  roots : owners snapshot.roots = some (.privateStorage 31)
  level : SnapshotLevelOwned owners snapshot.level
  intervals : owners snapshot.intervals = some restoreTemporaryRole
  reverse : owners snapshot.reverse = some (.privateStorage 30)

theorem snapshotReferenceOwners_ofSaved {state : OwnedHeap} {snapshot : DfsRestoreInputs}
    (saved : SnapshotSavedMemory state snapshot) : SnapshotReferenceOwners state.owners snapshot :=
  ⟨saved.childrenOwned, saved.parentsOwned, saved.rootsOwned, saved.levelOwned, saved.intervalsOwned, saved.reverseOwned⟩

theorem sourceMaintainedHistory_privateOwners {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    ∀ address token, before.owners address = some (.privateStorage token) → after.owners address = some (.privateStorage token) := by
  induction run with
  | done => exact fun _ _ owned => owned
  | primitives head tail ih =>
    intro address token owned
    exact ih (maintainedHistory_projection storage head) address token (maintainedHistory_oldOwners storage head address _ owned)
  | privateFrameWrite current head tail ih => exact ih (maintainedStorage_privateFrameWrite storage current head)
  | restore head tail ih =>
    intro address token owned
    exact ih (sourceDfsRestore_maintained storage head) address token ((sourceDfsRestore_privateFrame storage head address token owned).2.trans owned)

theorem snapshotReferenceOwners_transport {before after : StorageOwners} {snapshot : DfsRestoreInputs}
    (refs : SnapshotReferenceOwners before snapshot)
    (transport : ∀ address token, before address = some (.privateStorage token) → after address = some (.privateStorage token)) :
    SnapshotReferenceOwners after snapshot := by
  have level := refs.level
  cases value : snapshot.level <;> simp [SnapshotLevelOwned, value] at level
  · exact ⟨transport _ 7 refs.children, transport _ 30 refs.parents, transport _ 31 refs.roots, by simp [SnapshotLevelOwned, value],
      transport _ 7 refs.intervals, transport _ 30 refs.reverse⟩
  · exact ⟨transport _ 7 refs.children, transport _ 30 refs.parents, transport _ 31 refs.roots,
      by simpa [SnapshotLevelOwned, value] using transport _ 30 level, transport _ 7 refs.intervals, transport _ 30 refs.reverse⟩

theorem sourceHistory_snapshotReferenceOwners {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (refs : SnapshotReferenceOwners before.owners snapshot)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) : SnapshotReferenceOwners after.owners snapshot :=
  snapshotReferenceOwners_transport refs (sourceMaintainedHistory_privateOwners storage run)

universe u
variable {V : Type u}

theorem sourceInsertionProbe_snapshotReferenceOwners [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (refs : SnapshotReferenceOwners before.owners snapshot)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) : SnapshotReferenceOwners after.storage.owners snapshot :=
  sourceHistory_snapshotReferenceOwners storage refs (sourceInsertionLiteral_sourceHistory storage memory parents pre post run)

theorem sourceDeletionProbe_snapshotReferenceOwners {before after : OwnedHeap} {tree children intervals reverse graph pred : Nat}
    {source target : Int} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (refs : SnapshotReferenceOwners before.owners snapshot)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) : SnapshotReferenceOwners after.owners snapshot :=
  sourceHistory_snapshotReferenceOwners storage refs (sourceDeletionWhole_effect storage run).1

end LNF.Reducible.DfsD3
