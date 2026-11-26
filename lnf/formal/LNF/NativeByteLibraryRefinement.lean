module

public import LNF.NativeByteBulkMemory

public section

/-! Every existing owned word read/store/memset/memcpy event has an ordered
byte payload realization. Bulk events are retained, with original extents and
ownership/separation. These are library-interface payload effects; source
call/lifetime composition and installed library/compiler binding are separate. -/

set_option autoImplicit false
namespace LNF

inductive NativeByteLibraryMemoryEvent where
  | scalar (event : NativeByteMemoryEvent)
  | memset (buffer : NativeWordBuffer)
  | memcpy (source destination : NativeWordBuffer)

@[expose] def nativeWordMemoryEventBytes (event : NativeOwnedMemoryEvent) : NativeByteLibraryMemoryEvent :=
  match event with
  | .read buffer index value => .scalar (.read (nativeWordAddress buffer index) 8 value)
  | .write (.store buffer index value) => .scalar (.store (nativeWordAddress buffer index) 8 value)
  | .write (.memset buffer) => .memset buffer
  | .write (.memcpy source destination) => .memcpy source destination

inductive NativeOwnedByteLibraryStep (allocations : List NativeWordBuffer) : NativeByteLibraryMemoryEvent → NativeByteHeap → NativeByteHeap → Prop where
  | scalar {heap after : NativeByteHeap} {event : NativeByteMemoryEvent} :
      NativeOwnedByteStep allocations event heap after → NativeOwnedByteLibraryStep allocations (.scalar event) heap after
  | memset (heap : NativeByteHeap) (buffer : NativeWordBuffer) : NativeWordOwns allocations buffer →
      NativeOwnedByteLibraryStep allocations (.memset buffer) heap (nativeByteMemsetHeap heap buffer)
  | memcpy (heap : NativeByteHeap) (source destination : NativeWordBuffer) : NativeWordOwns allocations source → NativeWordOwns allocations destination →
      source.words = destination.words → NativeWordBuffersDisjoint source destination →
      NativeOwnedByteLibraryStep allocations (.memcpy source destination) heap (nativeByteMemcpyHeap heap source destination)

inductive NativeOwnedByteLibraryRun (allocations : List NativeWordBuffer) : List NativeByteLibraryMemoryEvent → NativeByteHeap → NativeByteHeap → Prop where
  | done (heap : NativeByteHeap) : NativeOwnedByteLibraryRun allocations [] heap heap
  | next {event : NativeByteLibraryMemoryEvent} {events : List NativeByteLibraryMemoryEvent} {heap middle after : NativeByteHeap} :
      NativeOwnedByteLibraryStep allocations event heap middle → NativeOwnedByteLibraryRun allocations events middle after →
      NativeOwnedByteLibraryRun allocations (event :: events) heap after

theorem nativeOwnedByteLibraryStep_valid (allocations : List NativeWordBuffer)
    {event : NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap} (step : NativeOwnedByteLibraryStep allocations event heap after)
    (valid : NativeByteHeapValid heap) : NativeByteHeapValid after := by
  cases step with
  | scalar actual => exact nativeOwnedByteRun_valid allocations (.next actual (.done _)) valid
  | memset => exact nativeByteMemsetHeap_valid heap valid _
  | memcpy => exact nativeByteMemcpyHeap_valid heap valid _ _

theorem nativeOwnedByteLibraryRun_valid (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap} (run : NativeOwnedByteLibraryRun allocations events heap after)
    (valid : NativeByteHeapValid heap) : NativeByteHeapValid after := by
  induction run with
  | done => exact valid
  | next step rest ih => exact ih (nativeOwnedByteLibraryStep_valid allocations step valid)

theorem nativeOwnedMemoryStep_library_bytes (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {event : NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap} (step : NativeOwnedMemoryStep allocations event wordHeap after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteLibraryStep allocations (nativeWordMemoryEventBytes event) heap afterHeap := by
  cases step with
  | read read =>
    have byteRead := nativeOwnedWordRead_byte allocations valid heap _ _ _ (by rw [← matching]; exact read)
    exact ⟨heap, matching.symm, .scalar (.read byteRead)⟩
  | write write =>
    cases write with
    | store wordHeap buffer index value owned inside =>
      have byteStore := nativeOwnedWordStore_byte allocations valid heap buffer index value owned inside
      exact ⟨_, by simpa only [← matching] using byteStore.2, .scalar byteStore.1⟩
    | memset wordHeap buffer owned =>
      have aligned := (nativeWordOwns_valid allocations valid buffer owned).2.1
      exact ⟨_, by simpa only [← matching] using nativeByteMemsetHeap_projection heap buffer aligned, .memset heap buffer owned⟩
    | memcpy wordHeap source destination sourceOwned destinationOwned size separate =>
      have sourceAligned := (nativeWordOwns_valid allocations valid source sourceOwned).2.1
      have destinationAligned := (nativeWordOwns_valid allocations valid destination destinationOwned).2.1
      exact ⟨_, by simpa only [← matching] using nativeByteMemcpyHeap_projection heap source destination sourceAligned destinationAligned,
        .memcpy heap source destination sourceOwned destinationOwned size separate⟩

theorem nativeOwnedMemoryRun_library_bytes (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events wordHeap after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap := by
  induction run generalizing heap with
  | done => exact ⟨heap, matching.symm, .done heap⟩
  | next step rest ih =>
    obtain ⟨middleHeap, middleMatching, actualStep⟩ := nativeOwnedMemoryStep_library_bytes allocations valid step heap matching
    obtain ⟨afterHeap, afterMatching, actualRest⟩ := ih middleHeap middleMatching.symm
    exact ⟨afterHeap, afterMatching, .next actualStep actualRest⟩

end LNF
