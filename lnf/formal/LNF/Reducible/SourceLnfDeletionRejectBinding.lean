module

public import LNF.Reducible.SourceLnfRejectSnapshotContents

public section

/-! Actual capture/full deletion/callback keeps original saved contents.
    The explicit rejection requires moved and therefore an actual snapshot/
    restore, excluding the skipped branch. Original target-data composition
    still needs callback owner/metadata transport derived from source effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfMovedArgument : Option Nat → Value
  | none => .none
  | some address => .reference address

theorem sourceCaptureDeletionReject_snapshotContents {before captured probed rejected : OwnedHeap}
    {tree children intervals reverse graph pred tuple : Nat} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred args.source args.target captured probed)
    (callback : SourceLnfDeletionRejectRun capture args probed rejected) :
    DfsSnapshotContents rejected.heap snapshot data := by
  have history := sourceDfsSnapshot_history storage save
  have capturedStorage := sourceDfsSnapshot_maintained storage save
  have childField := sourcePrimitiveHistory_succField storage (sourceDfsSnapshot_childField save) history
  have saved := sourceDfsSnapshot_savedMemory storage save
  have contents := sourceDfsSnapshot_contents reads save
  have preserved := sourceDeletionWhole_snapshotContents capturedStorage childField saved contents probe
  have current := deletionEffect_storage capturedStorage (sourceDeletionWhole_effect capturedStorage probe)
  exact sourceLnfDeletionRejectRun_snapshotContents current.core.live preserved.1 callback

inductive SourceBindDeletionRejectRun (capture : SourceLnfClosureCapture) (args : SourceLnfDeletionArguments)
    (children reverse graph : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | rethrow {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
      {prepared probed rejected after : OwnedHeap}
      (prepare : SourceCallerDeletionPrepareRun capture.tree children capture.overlay.intervals reverse
        args.source args.target before kind moved snapshot prepared)
      (probe : SourceDeletionWholeRun capture.tree children capture.overlay.intervals reverse graph capture.pred
        args.source args.target prepared probed)
      (movedBinding : args.moved = sourceLnfMovedArgument moved)
      (callback : SourceLnfDeletionRejectRun capture args probed rejected)
      (restore : SourceCallerMaybeRestoreRun capture.tree children capture.overlay.intervals reverse snapshot rejected after) :
      SourceBindDeletionRejectRun capture args children reverse graph before after

theorem sourceBindDeletionRejectRun_treeGate {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse graph : Nat}
    (run : SourceBindDeletionRejectRun capture args children reverse graph before after) :
    sourceTreeParentRead before.heap (.reference capture.tree) (.integer args.target) = some (.integer args.source) := by
  cases run with
  | @rethrow kind moved snapshot prepared probed rejected after prepare probe movedBinding callback restore =>
    have movedNonNone := sourceLnfDeletionRejectRun_moved callback
    have movedSome : moved.isSome = true := by
      cases moved with
      | none => simp [sourceLnfMovedArgument] at movedBinding; exact False.elim (movedNonNone movedBinding)
      | some address => rfl
    have snapshotSome := (sourceCallerDeletionPrepare_optionalGate prepare).2.mpr movedSome
    exact (sourceCallerDeletionPrepare_parentGate prepare).mp snapshotSome

theorem sourceBindDeletionRejectRun_restoreRequired {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse graph : Nat}
    (run : SourceBindDeletionRejectRun capture args children reverse graph before after) :
    ∃ rejected snapshot childTemporary intervalTemporary,
      SourceDfsRestoreRun capture.tree children capture.overlay.intervals reverse snapshot childTemporary intervalTemporary rejected after := by
  cases run with
  | @rethrow kind moved snapshot prepared probed rejected after prepare probe movedBinding callback restore =>
    have movedNonNone := sourceLnfDeletionRejectRun_moved callback
    have movedSome : moved.isSome = true := by
      cases moved with
      | none => simp [sourceLnfMovedArgument] at movedBinding; exact False.elim (movedNonNone movedBinding)
      | some address => rfl
    have snapshotSome := (sourceCallerDeletionPrepare_optionalGate prepare).2.mpr movedSome
    cases restore with
    | skipped => simp at snapshotSome
    | restored actual => exact ⟨_, _, _, _, actual⟩

end LNF.Reducible.DfsD3
