module

public import LNF.Reducible.SourceLnfCandidateGuards

public section

/-! Both actual seed set comprehensions, with fresh target allocations and
    the second source enumeration following completion of the first RHS. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCandidateSeedsRun (capture : SourceLnfClosureCapture) (excludeHead : Bool) (head : Int)
    (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | build {receiver : Value} {nodes values : List Int} {initial filtered : Nat}
      {started collected filtering after : OwnedHeap}
      (read : readSubscript before.heap (.reference capture.pred) (.integer head) = some receiver)
      (enumerate : deletionSetInts before.heap receiver = some nodes)
      (allocate : allocateOwned before initial (.privateStorage 59) (.set []) = some started)
      (collect : SourceLnfSeedComprehensionRun capture head initial nodes started collected)
      (reEnumerate : deletionSetInts collected.heap (.reference initial) = some values)
      (newSet : allocateOwned collected filtered (.privateStorage 60) (.set []) = some filtering)
      (filter : SourceLnfSeedFilterRun capture.overlay excludeHead head filtered values filtering after) :
      SourceLnfCandidateSeedsRun capture excludeHead head before filtered after

theorem sourceLnfCandidateSeedsRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {excludeHead : Bool} {head : Int} {filtered : Nat}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidateSeedsRun capture excludeHead head before filtered after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay ∧ origin filtered = none := by
  cases run with
  | build read enumerate allocate collect reEnumerate newSet filter =>
    have first := sourceLnfSeedComprehensionRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (sourceAllocation_originalFresh oldFrame allocate) (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) collect
    have fresh := sourceAllocation_originalFresh first.1 newSet
    have second := sourceLnfSeedFilterRun_protect (sourceLnfOverlayMemory_allocate first.2 newSet) fresh
      (existingObjects_trans first.1 (allocateOwned_existingObjects newSet)) filter
    exact ⟨second.1, second.2, fresh⟩

end LNF.Reducible.DfsD3
