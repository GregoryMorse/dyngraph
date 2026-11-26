module

public import LNF.Reducible.SourceLnfParentSets

public section

/-! Actual None/zero/seen short circuit, mark-before-attempt, root filter,
    rejection before parent read, and current parent handoff. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfRootGuard (heap : Heap) (seen : Nat) (header : Value) : Option Bool := do
  match header with
  | .none => return false
  | .integer node =>
    if node = 0 then return false
    let member ← nativeIntSetContains heap (.reference seen) node
    return !member
  | _ => none

inductive SourceLnfRootWalkRun (capture : SourceLnfClosureCapture) (seen : Nat) :
    Value → OwnedHeap → OwnedHeap → Bool → Prop where
  | done {header : Value} {state : OwnedHeap} (guard : sourceLnfRootGuard state.heap seen header = some false) :
      SourceLnfRootWalkRun capture seen header state state true
  | reject {head : Int} {before after : OwnedHeap} {marked : Heap}
      (guard : sourceLnfRootGuard before.heap seen (.integer head) = some true)
      (mark : SourceNativeGraphSetRun .add before.heap (.reference seen) head marked)
      (attempt : SourceLnfCandidateAttemptRun capture false head ⟨marked, before.owners⟩ after false) :
      SourceLnfRootWalkRun capture seen (.integer head) before after false
  | advance {head : Int} {next : Value} {before attempted after : OwnedHeap} {marked : Heap} {accepted : Bool}
      (guard : sourceLnfRootGuard before.heap seen (.integer head) = some true)
      (mark : SourceNativeGraphSetRun .add before.heap (.reference seen) head marked)
      (attempt : SourceLnfCandidateAttemptRun capture false head ⟨marked, before.owners⟩ attempted true)
      (parent : sourceTreeParentRead attempted.heap (.reference capture.tree) (.integer head) = some next)
      (tail : SourceLnfRootWalkRun capture seen next attempted after accepted) :
      SourceLnfRootWalkRun capture seen (.integer head) before after accepted

theorem sourceLnfRootWalkRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {seen : Nat} {header : Value} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (fresh : origin seen = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfRootWalkRun capture seen header before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | reject guard mark attempt =>
    exact sourceLnfCandidateAttemptRun_protect (sourceLnfOverlayMemory_nativeSet memory mark)
      (sourceLnfFreshSet_oldFrame fresh oldFrame mark) attempt
  | advance guard mark attempt parent tail ih =>
    have first := sourceLnfCandidateAttemptRun_protect (sourceLnfOverlayMemory_nativeSet memory mark)
      (sourceLnfFreshSet_oldFrame fresh oldFrame mark) attempt
    exact ih first.2 first.1

inductive SourceLnfRootListRun (capture : SourceLnfClosureCapture) (seen : Nat) :
    List Int → OwnedHeap → OwnedHeap → Bool → Prop where
  | done (state : OwnedHeap) : SourceLnfRootListRun capture seen [] state state true
  | reject {head : Int} {rest : List Int} {before after : OwnedHeap}
      (walk : SourceLnfRootWalkRun capture seen (.integer head) before after false) : SourceLnfRootListRun capture seen (head :: rest) before after false
  | advance {head : Int} {rest : List Int} {before middle after : OwnedHeap} {accepted : Bool}
      (walk : SourceLnfRootWalkRun capture seen (.integer head) before middle true)
      (tail : SourceLnfRootListRun capture seen rest middle after accepted) : SourceLnfRootListRun capture seen (head :: rest) before after accepted

theorem sourceLnfRootListRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {seen : Nat} {heads : List Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (fresh : origin seen = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfRootListRun capture seen heads before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | reject walk => exact sourceLnfRootWalkRun_protect memory fresh oldFrame walk
  | advance walk tail ih =>
    have first := sourceLnfRootWalkRun_protect memory fresh oldFrame walk
    exact ih first.2 first.1

inductive SourceLnfRootPhaseRun (capture : SourceLnfClosureCapture) (moved : Nat) (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | phase {parents seen : Nat} {collected started after : OwnedHeap} {heads : List Int} {accepted : Bool}
      (collect : SourceLnfParentsRun capture.tree moved before parents collected)
      (allocate : allocateOwned collected seen (.privateStorage 67) (.set []) = some started)
      (enumerate : deletionSetInts started.heap (.reference parents) = some heads)
      (loop : SourceLnfRootListRun capture seen heads started after accepted) : SourceLnfRootPhaseRun capture moved before after accepted

theorem sourceLnfRootPhaseRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {moved : Nat} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfRootPhaseRun capture moved before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | phase collect allocate enumerate loop =>
    have first := sourceLnfParentsRun_protect memory oldFrame collect
    exact sourceLnfRootListRun_protect (sourceLnfOverlayMemory_allocate first.2 allocate)
      (sourceAllocation_originalFresh first.1 allocate) (existingObjects_trans first.1 (allocateOwned_existingObjects allocate)) loop

theorem sourceLnfRootPhaseRun_parentSetFrame {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {moved : Nat} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfRootPhaseRun capture moved before after accepted) :
    ∃ parents values collected,
      SourceLnfParentsRun capture.tree moved before parents collected ∧
      collected.heap parents = some (.set values) ∧ after.heap parents = collected.heap parents := by
  cases run with
  | @phase parents seen collected started after heads accepted collect allocate enumerate loop =>
    have first := sourceLnfParentsRun_protect memory oldFrame collect
    obtain ⟨values, typed⟩ := sourceLnfParentsRun_set collect
    have rebased := sourceLnfOverlayMemory_parentOrigin first.2 typed
    have final := sourceLnfRootListRun_protect (sourceLnfOverlayMemory_allocate rebased.1 allocate)
      (sourceAllocation_originalFresh rebased.2 allocate) (existingObjects_trans rebased.2 (allocateOwned_existingObjects allocate)) loop
    have frame := final.1 parents (.set values) (by simp [sourceLnfParentSetOrigin])
    have result : after.heap parents = some (.set values) := by simpa [sourceLnfParentSetOrigin] using frame
    exact ⟨parents, values, collected, collect, typed, result.trans typed.symm⟩

end LNF.Reducible.DfsD3
