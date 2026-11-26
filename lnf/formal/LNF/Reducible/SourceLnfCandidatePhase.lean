module

public import LNF.Reducible.SourceLnfCandidateOrder

public section

/-! Entire first candidate loop after union/sort, preserving actual
    rejection break and each successful call's produced overlay state.
    Root/seen/demotion suffix and full caller control remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCandidateLoopRun (capture : SourceLnfClosureCapture) : List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceLnfCandidateLoopRun capture [] state state true
  | reject {head : Int} {rest : List Int} {before after : OwnedHeap}
      (attempt : SourceLnfCandidateAttemptRun capture true head before after false) :
      SourceLnfCandidateLoopRun capture (head :: rest) before after false
  | advance {head : Int} {rest : List Int} {before middle after : OwnedHeap} {accepted : Bool}
      (attempt : SourceLnfCandidateAttemptRun capture true head before middle true)
      (tail : SourceLnfCandidateLoopRun capture rest middle after accepted) :
      SourceLnfCandidateLoopRun capture (head :: rest) before after accepted

theorem sourceLnfCandidateLoopRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {heads : List Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidateLoopRun capture heads before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | reject attempt => exact sourceLnfCandidateAttemptRun_protect memory oldFrame attempt
  | advance attempt tail ih =>
    have first := sourceLnfCandidateAttemptRun_protect memory oldFrame attempt
    exact ih first.2 first.1

inductive SourceLnfCandidatePhaseRun (capture : SourceLnfClosureCapture) (moved affected : Nat)
    (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | phase {ordered after : OwnedHeap} {ordering : Nat} {heads : List Int} {accepted : Bool}
      (sort : SourceLnfCandidateOrderRun capture.overlay moved affected before ordering ordered)
      (enumerate : deletionArrayInts ordered.heap (.reference ordering) = some heads)
      (loop : SourceLnfCandidateLoopRun capture heads ordered after accepted) :
      SourceLnfCandidatePhaseRun capture moved affected before after accepted

theorem sourceLnfCandidatePhaseRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {moved affected : Nat} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidatePhaseRun capture moved affected before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | phase sort enumerate loop =>
    have first := sourceLnfCandidateOrderRun_protect memory oldFrame sort
    exact sourceLnfCandidateLoopRun_protect first.2 first.1 loop

theorem sourceLnfClearPrefix_candidates_originalFields {before cleared after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved affected : Nat} {accepted : Bool}
    (live : StorageLive before)
    (prefixRun : SourceLnfRehangClearPrefixRun capture.overlay types moved affected before cleared)
    (phase : SourceLnfCandidatePhaseRun capture moved affected cleared after accepted) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after capture.overlay := by
  have first := sourceLnfRehangClearPrefix_originalFields live prefixRun
  exact sourceLnfCandidatePhaseRun_protect first.2.1 first.1 phase

theorem sourceLnfClearPrefix_candidates_maintainedLNF {before cleared after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved affected counts : Nat} {accepted : Bool}
    {countValues : List Value} {headerValues typeValues : Int → Option Value} {headerOrder typeOrder : List Int}
    (live : StorageLive before) (countsRead : before.heap counts = some (.array countValues))
    (headersRead : before.heap capture.overlay.headers = some (.dictionary headerValues headerOrder))
    (typesRead : before.heap types = some (.dictionary typeValues typeOrder))
    (prefixRun : SourceLnfRehangClearPrefixRun capture.overlay types moved affected before cleared)
    (phase : SourceLnfCandidatePhaseRun capture moved affected cleared after accepted) :
    after.heap counts = before.heap counts ∧ after.heap capture.overlay.headers = before.heap capture.overlay.headers ∧ after.heap types = before.heap types := by
  have frame := (sourceLnfClearPrefix_candidates_originalFields live prefixRun phase).1
  exact ⟨frame _ _ countsRead, frame _ _ headersRead, frame _ _ typesRead⟩

theorem sourceLnfClearPrefix_candidates_DFSData {before cleared after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved affected tree children intervals reverse : Nat} {accepted : Bool}
    {data : DfsSnapshotPayload}
    (live : StorageLive before) (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (prefixRun : SourceLnfRehangClearPrefixRun capture.overlay types moved affected before cleared)
    (phase : SourceLnfCandidatePhaseRun capture moved affected cleared after accepted) :
    DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (fun address object typed _ =>
    (sourceLnfClearPrefix_candidates_originalFields live prefixRun phase).1 address object typed)

def sourceLnfCandidateListOrigin (ordering : Nat) (values : List Value) : Heap :=
  fun address => if address = ordering then some (.array values) else none

theorem sourceLnfCandidateLoopRun_listFrame {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {heads : List Int} {accepted : Bool} {ordering : Nat} {values : List Value}
    (memory : SourceLnfOverlayMemory origin before capture.overlay)
    (typed : before.heap ordering = some (.array values)) (owned : before.owners ordering = some (.privateStorage 62))
    (run : SourceLnfCandidateLoopRun capture heads before after accepted) : after.heap ordering = before.heap ordering := by
  have headsDifferent := storage_roles_separate before.owners capture.overlay.heads ordering _ _ memory.headsOwned owned (by decide)
  have committedDifferent := storage_roles_separate before.owners capture.overlay.committed ordering _ _ memory.committedOwned owned (by decide)
  have tupleDifferent := storage_roles_separate before.owners capture.overlay.tuple ordering _ _ memory.tupleOwned owned (by decide)
  have rebased : SourceLnfOverlayMemory (sourceLnfCandidateListOrigin ordering values) before capture.overlay :=
    ⟨memory.live, by simp [sourceLnfCandidateListOrigin, headsDifferent],
      by simp [sourceLnfCandidateListOrigin, committedDifferent],
      by simp [sourceLnfCandidateListOrigin, tupleDifferent],
      memory.headsOwned, memory.committedOwned, memory.tupleOwned, memory.headsTyped, memory.committedTyped, memory.tupleTyped⟩
  have frame : ExistingObjectFrame (sourceLnfCandidateListOrigin ordering values) before.heap := by
    intro address object read
    by_cases same : address = ordering
    · subst address
      simpa [sourceLnfCandidateListOrigin] using typed
    · simp [sourceLnfCandidateListOrigin, same] at read
  have resultFrame := sourceLnfCandidateLoopRun_protect rebased frame run
  have array := resultFrame.1 ordering (.array values) (by simp [sourceLnfCandidateListOrigin])
  have final : after.heap ordering = some (.array values) := by simpa [sourceLnfCandidateListOrigin] using array
  exact final.trans typed.symm

theorem sourceLnfCandidatePhaseRun_listFrame {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {moved affected : Nat} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidatePhaseRun capture moved affected before after accepted) :
    ∃ ordering values ordered,
      SourceLnfCandidateOrderRun capture.overlay moved affected before ordering ordered ∧
      ordered.heap ordering = some (.array values) ∧ after.heap ordering = ordered.heap ordering := by
  cases run with
  | phase sort enumerate loop =>
    have first := sourceLnfCandidateOrderRun_protect memory oldFrame sort
    obtain ⟨⟨values, typed⟩, owned⟩ := sourceLnfCandidateOrderRun_array sort
    exact ⟨_, values, _, sort, typed, sourceLnfCandidateLoopRun_listFrame first.2 typed owned loop⟩

end LNF.Reducible.DfsD3
