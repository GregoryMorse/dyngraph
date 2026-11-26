module

public import LNF.NativeInt32Counter
public import LNF.NativeByteLifetime
public import LNF.NativeGCLayout

public section

/-! Literal untracked GC_Del branch: current next-word test, positive-only
four-byte generation count decrement, whole owner lifetime release. Context/
callback/physical allocator implementation and installed ABI remain separate. -/

set_option autoImplicit false
namespace LNF

inductive NativeGCDeleteUntrackedRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat) :
    List NativeWordBuffer → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | delete {afterCount after : NativeByteHeap} {afterAllocations : List NativeWordBuffer} {countEvents : List NativeByteMemoryEvent} :
      NativeOwnedByteRead allocations heap gcBase 8 0 →
      NativeInt32PositiveDecrementRun allocations heap countAddress count afterCount countEvents →
      NativeByteReleaseStep allocations afterCount (nativeGCAllocationBuffer gcBase payloadWords) afterAllocations after →
      NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after
        (.read gcBase 8 0 :: countEvents)

theorem nativeGCDeleteUntrackedRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat)
    (untracked : NativeOwnedByteRead allocations heap gcBase 8 0) (countRead : NativeOwnedByteRead allocations heap countAddress 4 count)
    (bounded : count < 2 ^ 31) (live : nativeGCAllocationBuffer gcBase payloadWords ∈ allocations) :
    ∃ afterAllocations after events, NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after events := by
  obtain ⟨afterCount, countEvents, counter⟩ := nativeInt32PositiveDecrementRun_exists allocations heap countAddress count countRead bounded
  exact ⟨_, _, _, .delete untracked counter (.release allocations afterCount _ live)⟩

theorem nativeGCDeleteUntrackedRun_project (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after events) :
    ∃ afterCount, NativeOwnedByteRun allocations events heap afterCount ∧
      NativeByteReleaseStep allocations afterCount (nativeGCAllocationBuffer gcBase payloadWords) afterAllocations after ∧
      nativeByteLoadLE afterCount countAddress 4 = some (count - 1) ∧ events.length = (if count = 0 then 2 else 4) := by
  cases run with
  | delete read counter release =>
    have memory := nativeInt32PositiveDecrementRun_memory allocations heap countAddress count counter
    exact ⟨_, .next (.read read) memory.1, release, nativeInt32PositiveDecrementRun_result allocations heap countAddress count counter,
      by simp only [List.length_cons]; split <;> split at memory <;> omega⟩

theorem nativeGCDeleteUntrackedRun_count (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after events)
    (separate : NativeByteBuffersDisjoint ⟨gcBase, 8 * (2 + payloadWords)⟩ ⟨countAddress, 4⟩) :
    nativeByteLoadLE after countAddress 4 = some (count - 1) := by
  obtain ⟨afterCount, memory, release, countWord, length⟩ := nativeGCDeleteUntrackedRun_project allocations heap gcBase payloadWords countAddress count run
  cases release
  apply Eq.trans _ countWord
  apply nativeByteLoadLE_frame
  intro address lower upper
  have outside : ¬ NativeByteAllocationMember (nativeGCAllocationBuffer gcBase payloadWords) address := by
    change ¬ (gcBase ≤ address ∧ address < gcBase + 8 * (2 + payloadWords))
    change gcBase + 8 * (2 + payloadWords) ≤ countAddress ∨ countAddress + 4 ≤ gcBase at separate
    omega
  simp [nativeByteInvalidateHeap, outside]

theorem nativeGCDeleteUntrackedRun_invalid (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after events)
    (valid : NativeWordAllocationsValid allocations) (positive : 0 < payloadWords) :
    afterAllocations = nativeWordRetireAllocations allocations (nativeGCAllocationBuffer gcBase payloadWords) ∧
      ¬ NativeWordOwns afterAllocations ⟨nativeGCObjectAddress gcBase, payloadWords⟩ := by
  obtain ⟨afterCount, memory, release, countWord, length⟩ := nativeGCDeleteUntrackedRun_project allocations heap gcBase payloadWords countAddress count run
  cases release with
  | release live => exact ⟨rfl, nativeGCAllocation_release_invalid allocations valid gcBase payloadWords live positive⟩

theorem nativeGCDeleteUntrackedRun_view_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase payloadWords countAddress count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun allocations heap gcBase payloadWords countAddress count afterAllocations after events)
    (view : NativeWordBuffer) (ownerSeparate : NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase payloadWords) view)
    (countSeparate : NativeByteBuffersDisjoint ⟨countAddress, 4⟩ ⟨view.base, 8 * view.words⟩)
    (aligned : gcBase % 8 = 0) (address : Nat) (member : NativeWordMember view address) :
    nativeAlignedByteWordHeap after address = nativeAlignedByteWordHeap heap address := by
  cases run with
  | delete read counter release =>
    rename_i afterCount countEvents
    have countFrame : ∀ address, NativeWordMember view address → nativeAlignedByteWordHeap afterCount address = nativeAlignedByteWordHeap heap address := by
      intro word inside
      by_cases wordAligned : word % 8 = 0
      · rw [nativeAlignedByteWordHeap_at _ word wordAligned, nativeAlignedByteWordHeap_at heap word wordAligned]
        cases counter with
        | zero => rfl
        | positive => exact nativeByteStoreLE_word_frame heap countAddress 4 (count - 1) view countSeparate word inside
      · simp [nativeAlignedByteWordHeap, wordAligned]
    cases release
    rw [nativeByteInvalidateHeap_projection _ _ aligned]
    exact (nativeWordRetireHeap_frame _ _ view ownerSeparate address member).trans (countFrame address member)

end LNF
