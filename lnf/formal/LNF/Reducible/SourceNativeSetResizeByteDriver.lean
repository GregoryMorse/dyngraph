module

public import LNF.Reducible.SourceNativeSetResizeFootprintDriver
public import LNF.NativeByteLifetimeFrames

public section

/-! SAME computed resize, byte bulk payload, fresh allocation and original
owner retirement. Every protected live client keeps all its actual bytes,
including uninitialized padding. Current integer fields and ghost decoding
are derived from these effects and retained ownership, not assumed outputs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeSetResizeMemoryExit_byte_frames (object original oldSlots : Nat)
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap body after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (memory : NativeOwnedMemoryRun allocations events wordHeap body) (regions : List NativeWordBuffer)
    (footprint : NativeMemoryWritesWithin events regions)
    (exit : NativeSetResizeExitStep object original oldSlots allocations body afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap byteEvents afterAllocations afterHeap ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
        (∀ region, region ∈ regions → NativeWordBuffersDisjoint region kept) →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original oldSlots) kept →
        NativeWordOwns afterAllocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → afterHeap byte = heap byte := by
  obtain ⟨bodyHeap, bodyMatching, actualBody, bodyFrames⟩ := nativeOwnedMemoryRun_library_bytes_frames allocations valid memory regions footprint heap matching
  obtain ⟨afterHeap, exitEvents, afterMatching, actualExit, exitFrames⟩ := nativeSetResizeExitStep_byte_frames object original oldSlots exit valid bodyHeap bodyMatching.symm
  refine ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append (nativeOwnedByteLibraryRun_lifetime allocations actualBody) actualExit, ?_⟩
  intro kept owned positive separate oldSeparate
  have last := exitFrames kept owned positive oldSeparate
  exact ⟨last.1, fun byte member => (last.2 byte member).trans
    (bodyFrames ⟨kept.base, 8 * kept.words⟩ (by intro region present; exact separate region present) byte member.1 member.2)⟩

omit [DecidableEq V] in
theorem nativeSetResizeFootprintPath_byte_frames (object original oldSlots scratch minimum : Nat) (malloc : Nat → Option Nat)
    {choice : NativeSetResizeChoice} {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap}
    (path : NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc choice allocations wordHeap afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
        NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original oldSlots) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns afterAllocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → afterHeap byte = heap byte := by
  cases path with
  | noop memory footprint =>
    obtain ⟨afterHeap, afterMatching, actual, frames⟩ := nativeOwnedMemoryRun_library_bytes_frames allocations valid memory [] footprint heap matching
    exact ⟨afterHeap, _, afterMatching, nativeOwnedByteLibraryRun_lifetime allocations actual,
      fun kept owned positive objectSeparate oldSeparate scratchSeparate => ⟨owned,
        fun byte member => frames ⟨kept.base, 8 * kept.words⟩ (by intro region present; cases present) byte member.1 member.2⟩⟩
  | memoryError allocation =>
    obtain ⟨afterHeap, events, afterMatching, actual, frames⟩ := nativeSetTableMallocStep_byte_frames malloc _ allocation heap matching
    exact ⟨afterHeap, events, afterMatching, actual, fun kept owned positive objectSeparate oldSeparate scratchSeparate => frames kept owned⟩
  | smallCopy memory footprint exit =>
    obtain ⟨afterHeap, events, afterMatching, actual, frames⟩ := nativeSetResizeMemoryExit_byte_frames object original oldSlots memory _ footprint exit valid heap matching
    refine ⟨afterHeap, events, afterMatching, actual, ?_⟩
    intro kept owned positive objectSeparate oldSeparate scratchSeparate
    exact frames kept owned positive (by
      intro region present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact objectSeparate
      · exact scratchSeparate) oldSeparate
  | shrink memory footprint exit =>
    obtain ⟨afterHeap, events, afterMatching, actual, frames⟩ := nativeSetResizeMemoryExit_byte_frames object original oldSlots memory _ footprint exit valid heap matching
    refine ⟨afterHeap, events, afterMatching, actual, ?_⟩
    intro kept owned positive objectSeparate oldSeparate scratchSeparate
    exact frames kept owned positive (by
      intro region present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl kept) objectSeparate
      · exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl kept) objectSeparate) oldSeparate
  | @allocated pointer allocations allocatedAllocations afterAllocations wordHeap allocatedHeap body after events allocation memory footprint exit =>
    obtain ⟨allocatedBytes, allocationEvents, allocatedMatching, actualAllocation, allocationFrames⟩ := nativeSetTableMallocStep_byte_frames malloc _ allocation heap matching
    have allocatedValid := (nativeByteLibraryLifetimeRun_valid actualAllocation valid heapValid).1
    obtain ⟨afterHeap, bodyEvents, afterMatching, actualBody, bodyFrames⟩ := nativeSetResizeMemoryExit_byte_frames object original oldSlots memory _ footprint exit allocatedValid allocatedBytes allocatedMatching.symm
    refine ⟨afterHeap, allocationEvents ++ bodyEvents, afterMatching, nativeByteLibraryLifetimeRun_append actualAllocation actualBody, ?_⟩
    intro kept owned positive objectSeparate oldSeparate scratchSeparate
    have before := allocationFrames kept owned
    have final := bodyFrames kept before.1 positive (by
      intro region present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl kept) objectSeparate
      · exact nativeSetTableMallocStep_separate malloc _ allocation kept owned) oldSeparate
    exact ⟨final.1, fun byte member => (final.2 byte member).trans (before.2 byte member)⟩

theorem nativeSetResizeDriver_byte_fields_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original scratch minimum : Nat) (signed : minimum < 2 ^ 63) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) dummy objectValue object original state)
    (storage : NativeSetStorage allocations object original state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (ready : NativeSetCallReady allocations object original state.array.entries.length scratch) :
    ∃ choice result afterHeap events, nativeSetResizeChoice (nativeAlignedByteWordHeap heap) object minimum malloc = some choice ∧
      NativeSetResizeFootprintPath object original state.array.entries.length scratch minimum malloc choice allocations (nativeAlignedByteWordHeap heap) result.allocations result.heap ∧
      NativeSetResizeDriverPost allocations (nativeAlignedByteWordHeap heap) dummy objectValue object original minimum malloc state choice result ∧
      NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch ∧
      nativeAlignedByteWordHeap afterHeap = result.heap ∧
      NativeByteLibraryLifetimeRun allocations heap events result.allocations afterHeap ∧ NativeByteHeapValid afterHeap ∧
      (∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
        NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns result.allocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → afterHeap byte = heap byte) ∧
      (∀ key size digits, NativeLongFields allocations heap key size digits →
        NativeWordOwns allocations (nativeLongPayloadBuffer key size) →
        NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeLongPayloadBuffer key size) →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeLongPayloadBuffer key size) →
        NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer key size) →
        NativeLongFields result.allocations afterHeap key size digits ∧
          nativeLongObjectValue afterHeap key = nativeLongObjectValue heap key ∧ nativeLongDecodedValue afterHeap key = nativeLongDecodedValue heap key) := by
  obtain ⟨choice, result, selected, path, post, destination, wordFrames⟩ := nativeSetResizeFootprintDriver_exists allocations valid
    (nativeAlignedByteWordHeap heap) (nativeAlignedByteWordHeap_valid heap heapValid) dummy dummyPositive dummyBound objectValue object original scratch minimum signed malloc
    provenance state represented storage allocation countMatch request (fun external => (ready.1 external).1) (fun external => (ready.1 external).2) ready.2.1 ready.2.2.1
  obtain ⟨afterHeap, events, afterMatching, actual, frames⟩ := nativeSetResizeFootprintPath_byte_frames object original state.array.entries.length scratch minimum malloc path valid heap heapValid rfl
  have clientPath := nativeSetResizeFootprintPath_project object original state.array.entries.length scratch minimum malloc path
  have afterReady := nativeSetResizeDriver_destination_ready allocations (nativeAlignedByteWordHeap heap) dummy objectValue object original scratch minimum malloc state represented
    storage allocation countMatch ready choice result selected clientPath post destination
  refine ⟨choice, result, afterHeap, events, selected, path, post, afterReady, afterMatching, actual,
    (nativeByteLibraryLifetimeRun_valid actual valid heapValid).2, frames, ?_⟩
  intro key size digits fields owned objectSeparate oldSeparate scratchSeparate
  have retained := frames (nativeLongPayloadBuffer key size) owned (by change 0 < 3 + (size.natAbs + 1) / 2; omega)
    objectSeparate oldSeparate scratchSeparate
  exact nativeLongFields_live_payload_frame allocations result.allocations heap afterHeap key size digits fields retained.1
    (by intro byte lower upper; exact retained.2 byte ⟨lower, upper⟩)

end LNF.Reducible
