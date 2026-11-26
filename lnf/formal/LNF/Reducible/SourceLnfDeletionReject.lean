module

public import LNF.Reducible.SourceLnfRehangWhole

public section

/-! Actual do_dec rejection prefix: curloops={}, inert local definition,
    moved-is-not-None gate, SAME make/rehang, demotes-is-None and ValueError
    before commit. Exception identity/control is logical; physical exception
    allocation/interpreter correspondence and whole caller closure are open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceLnfDeletionArguments where
  source : Int
  target : Int
  isForward : Bool
  counts : Nat
  types : Nat
  moved : Value

inductive SourceLnfDeletionRejectRun (capture : SourceLnfClosureCapture) (args : SourceLnfDeletionArguments)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | irreducible {curloops moved : Nat} {started made after : OwnedHeap}
      (allocate : allocateOwned before curloops (.privateStorage 70) (.dictionary (fun _ => none) []) = some started)
      (movedRead : args.moved = .reference moved)
      (make : SourceMakeLnfOverlayRun capture.overlay started made)
      (repair : SourceLnfRehangRepairRun capture args.types moved made after .none) :
      SourceLnfDeletionRejectRun capture args before after

theorem sourceLnfDeletionRejectRun_moved {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} (run : SourceLnfDeletionRejectRun capture args before after) : args.moved ≠ .none := by
  cases run with
  | irreducible allocate movedRead make repair => simp [movedRead]

theorem sourceLnfDeletionRejectRun_originalFields {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} (live : StorageLive before)
    (run : SourceLnfDeletionRejectRun capture args before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | irreducible allocate movedRead make repair =>
    have first := allocateOwned_existingObjects allocate
    have second := sourceMakeOverlay_rehang_originalFields (allocateOwned_live live allocate) make repair
    exact existingObjects_trans first second.1

theorem sourceLnfDeletionRejectRun_maintainedLNF {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {countValues : List Value}
    {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (live : StorageLive before) (countsRead : before.heap args.counts = some (.array countValues))
    (headersRead : before.heap capture.overlay.headers = some (.dictionary headerValues headerOrder))
    (typesRead : before.heap args.types = some (.dictionary typeValues typeOrder))
    (run : SourceLnfDeletionRejectRun capture args before after) :
    after.heap args.counts = before.heap args.counts ∧ after.heap capture.overlay.headers = before.heap capture.overlay.headers ∧
      after.heap args.types = before.heap args.types := by
  have frame := sourceLnfDeletionRejectRun_originalFields live run
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

theorem sourceLnfDeletionRejectRun_DFSData {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (live : StorageLive before) (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceLnfDeletionRejectRun capture args before after) : DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (fun address object typed _ => sourceLnfDeletionRejectRun_originalFields live run address object typed)

end LNF.Reducible.DfsD3
