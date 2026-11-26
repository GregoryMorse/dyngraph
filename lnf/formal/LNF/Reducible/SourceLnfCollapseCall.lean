module

public import LNF.Reducible.SourceLnfCollapseRun

public section

/-! Logical lexical capture and call token protocol. The same capture binds
    initializer, readonly helper operands, tree/pred receivers and collapse
    execution. Current tuple metadata is produced by actual earlier effects.
    This does not assert physical Python closure/interpreter correspondence. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCapturedMakeRun (capture : SourceLnfClosureCapture) (before : OwnedHeap) : OwnedHeap → Prop where
  | make {after : OwnedHeap} (run : SourceMakeLnfOverlayRun capture.overlay before after) :
      SourceLnfCapturedMakeRun capture before after

inductive SourceLnfCollapseCallRun (capture : SourceLnfClosureCapture) (callee : Value) (head : Int) (seeds : Nat)
    (before : OwnedHeap) : OwnedHeap → Value → Prop where
  | rejected {after : OwnedHeap} (token : callee = .local capture.overlay.collapseToken)
      (run : SourceLnfCollapseRun capture head seeds before after none) :
      SourceLnfCollapseCallRun capture callee head seeds before after .none
  | accepted {after : OwnedHeap} {body : Nat} (token : callee = .local capture.overlay.collapseToken)
      (run : SourceLnfCollapseRun capture head seeds before after (some body)) :
      SourceLnfCollapseCallRun capture callee head seeds before after (.reference body)

theorem sourceLnfCollapseCallRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {callee result : Value} {head : Int} {seeds : Nat}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (call : SourceLnfCollapseCallRun capture callee head seeds before after result) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases call with
  | rejected token run => exact sourceLnfCollapseRun_protect memory oldFrame run
  | accepted token run => exact sourceLnfCollapseRun_protect memory oldFrame run

theorem sourceLnfCapturedMake_call_originalFields {before made after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {callee result : Value} {head : Int} {seeds : Nat}
    (live : StorageLive before) (make : SourceLnfCapturedMakeRun capture before made)
    (call : SourceLnfCollapseCallRun capture callee head seeds made after result) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after capture.overlay ∧
      readSubscript after.heap (.reference capture.overlay.tuple) (.integer 4) = some callee := by
  cases make with
  | make run =>
    have first := sourceLnfCollapseCallRun_protect (sourceMakeLnfOverlay_memory live run) (sourceMakeLnfOverlay_existingFrame run) call
    have tuple := (sourceLnfOverlayMemory_unpacked first.2).2.2.2.2
    cases call with
    | rejected token run => exact ⟨first.1, first.2, token ▸ tuple⟩
    | accepted token run => exact ⟨first.1, first.2, token ▸ tuple⟩

theorem sourceLnfCollapseCall_maintainedLNF {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {callee result : Value} {head : Int} {seeds counts types : Nat}
    {countValues : List Value} {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (countsRead : origin counts = some (.array countValues))
    (headersRead : origin capture.overlay.headers = some (.dictionary headerValues headerOrder))
    (typesRead : origin types = some (.dictionary typeValues typeOrder))
    (call : SourceLnfCollapseCallRun capture callee head seeds before after result) :
    after.heap counts = origin counts ∧ after.heap capture.overlay.headers = origin capture.overlay.headers ∧ after.heap types = origin types := by
  have frame := (sourceLnfCollapseCallRun_protect memory oldFrame call).1
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

theorem sourceLnfCollapseCall_DFSData {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {callee result : Value} {head : Int} {seeds tree children intervals reverse : Nat}
    {data : DfsSnapshotPayload}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (reads : DfsSnapshotReads origin tree children intervals reverse data)
    (call : SourceLnfCollapseCallRun capture callee head seeds before after result) :
    DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (fun address object typed _ =>
    (sourceLnfCollapseCallRun_protect memory oldFrame call).1 address object typed)

end LNF.Reducible.DfsD3
