module

public import LNF.Reducible.SourceLnfDemotionReturn

public section

/-! Entire finite normal _rehang_repair with its actual unpack, affected,
    clearing, candidate/root rejection and final returned demotion list.
    Original-field frames derive from the same chronological operations.
    Stable/native sort and full caller/physical-domain closure remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfOverlayUnpack (heap : Heap) (layout : SourceLnfOverlayLayout) : Prop :=
  readSubscript heap (.reference layout.tuple) (.integer 0) = some (.reference layout.heads) ∧
  readSubscript heap (.reference layout.tuple) (.integer 1) = some (.reference layout.committed) ∧
  readSubscript heap (.reference layout.tuple) (.integer 2) = some (.local layout.effToken) ∧
  readSubscript heap (.reference layout.tuple) (.integer 3) = some (.local layout.findToken) ∧
  readSubscript heap (.reference layout.tuple) (.integer 4) = some (.local layout.collapseToken)

theorem sourceLnfOverlayMemory_unpackRun {origin : Heap} {before : OwnedHeap} {layout : SourceLnfOverlayLayout}
    (memory : SourceLnfOverlayMemory origin before layout) : sourceLnfOverlayUnpack before.heap layout :=
  sourceLnfOverlayMemory_unpacked memory

inductive SourceLnfRehangRepairRun (capture : SourceLnfClosureCapture) (types moved : Nat)
    (before : OwnedHeap) : OwnedHeap → Value → Prop where
  | candidateReject {affected : Nat} {collected cleared after : OwnedHeap}
      (unpack : sourceLnfOverlayUnpack before.heap capture.overlay)
      (collect : SourceLnfAffectedRun capture.overlay types moved affected before collected)
      (clear : SourceLnfClearRun capture.overlay moved affected collected cleared)
      (candidates : SourceLnfCandidatePhaseRun capture moved affected cleared after false) :
      SourceLnfRehangRepairRun capture types moved before after .none
  | rootReject {affected : Nat} {collected cleared candidatesDone after : OwnedHeap}
      (unpack : sourceLnfOverlayUnpack before.heap capture.overlay)
      (collect : SourceLnfAffectedRun capture.overlay types moved affected before collected)
      (clear : SourceLnfClearRun capture.overlay moved affected collected cleared)
      (candidates : SourceLnfCandidatePhaseRun capture moved affected cleared candidatesDone true)
      (roots : SourceLnfRootPhaseRun capture moved candidatesDone after false) :
      SourceLnfRehangRepairRun capture types moved before after .none
  | accepted {affected demotes : Nat} {collected cleared candidatesDone rooted after : OwnedHeap}
      (unpack : sourceLnfOverlayUnpack before.heap capture.overlay)
      (collect : SourceLnfAffectedRun capture.overlay types moved affected before collected)
      (clear : SourceLnfClearRun capture.overlay moved affected collected cleared)
      (candidates : SourceLnfCandidatePhaseRun capture moved affected cleared candidatesDone true)
      (roots : SourceLnfRootPhaseRun capture moved candidatesDone rooted true)
      (result : SourceLnfDemotionReturnRun capture.overlay types affected rooted demotes after) :
      SourceLnfRehangRepairRun capture types moved before after (.reference demotes)

theorem sourceLnfRehangRepairRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved : Nat} {result : Value}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfRehangRepairRun capture types moved before after result) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | candidateReject unpack collect clear candidates =>
    have first := sourceLnfAffectedRun_protect memory oldFrame collect
    have second := sourceLnfClearRun_protect first.2.1 first.1 clear
    exact sourceLnfCandidatePhaseRun_protect second.2 second.1 candidates
  | rootReject unpack collect clear candidates roots =>
    have first := sourceLnfAffectedRun_protect memory oldFrame collect
    have second := sourceLnfClearRun_protect first.2.1 first.1 clear
    have third := sourceLnfCandidatePhaseRun_protect second.2 second.1 candidates
    exact sourceLnfRootPhaseRun_protect third.2 third.1 roots
  | accepted unpack collect clear candidates roots result =>
    have first := sourceLnfAffectedRun_protect memory oldFrame collect
    have second := sourceLnfClearRun_protect first.2.1 first.1 clear
    have third := sourceLnfCandidatePhaseRun_protect second.2 second.1 candidates
    have fourth := sourceLnfRootPhaseRun_protect third.2 third.1 roots
    have fifth := sourceLnfDemotionReturnRun_protect fourth.2 fourth.1 result
    exact ⟨fifth.1, fifth.2.1⟩

theorem sourceLnfRehangRepairRun_returnShape {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved : Nat} {result : Value}
    (run : SourceLnfRehangRepairRun capture types moved before after result) :
    result = .none ∨ ∃ target, result = .reference target := by
  cases run with
  | candidateReject => exact Or.inl rfl
  | rootReject => exact Or.inl rfl
  | accepted => exact Or.inr ⟨_, rfl⟩

theorem sourceMakeOverlay_rehang_originalFields {before made after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved : Nat} {result : Value}
    (live : StorageLive before) (make : SourceMakeLnfOverlayRun capture.overlay before made)
    (repair : SourceLnfRehangRepairRun capture types moved made after result) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after capture.overlay :=
  sourceLnfRehangRepairRun_protect (sourceMakeLnfOverlay_memory live make) (sourceMakeLnfOverlay_existingFrame make) repair

theorem sourceMakeOverlay_rehang_maintainedLNF {before made after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved counts : Nat} {result : Value}
    {countValues : List Value} {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (live : StorageLive before) (countsRead : before.heap counts = some (.array countValues))
    (headersRead : before.heap capture.overlay.headers = some (.dictionary headerValues headerOrder))
    (typesRead : before.heap types = some (.dictionary typeValues typeOrder))
    (make : SourceMakeLnfOverlayRun capture.overlay before made)
    (repair : SourceLnfRehangRepairRun capture types moved made after result) :
    after.heap counts = before.heap counts ∧ after.heap capture.overlay.headers = before.heap capture.overlay.headers ∧ after.heap types = before.heap types := by
  have frame := (sourceMakeOverlay_rehang_originalFields live make repair).1
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

theorem sourceMakeOverlay_rehang_DFSData {before made after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved tree children intervals reverse : Nat} {result : Value}
    {data : DfsSnapshotPayload}
    (live : StorageLive before) (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (make : SourceMakeLnfOverlayRun capture.overlay before made)
    (repair : SourceLnfRehangRepairRun capture types moved made after result) : DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (fun address object typed _ =>
    (sourceMakeOverlay_rehang_originalFields live make repair).1 address object typed)

end LNF.Reducible.DfsD3
