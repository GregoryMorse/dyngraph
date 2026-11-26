module

public import LNF.Reducible.SourceNativeSetResizeDestinationGeometry
public import LNF.NativeByteLibraryLifetime
public import LNF.NativeByteLifetimeFrames
import LNF.Reducible.SourceNativeSetResizeByteDriver
public import LNF.Reducible.SourceNativeSetResizeFootprintDriver

public section

/-! The SAME ordinary byte resize construction retains its internally chosen
physical destination together with the actual allocation/retirement path. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetResizeDriver_byte_destination_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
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
      result.destination = nativeSetResizeExpectedDestination object original choice ∧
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
  refine ⟨choice, result, afterHeap, events, selected, path, post, destination, afterReady, afterMatching, actual,
    (nativeByteLibraryLifetimeRun_valid actual valid heapValid).2, frames, ?_⟩
  intro key size digits fields owned objectSeparate oldSeparate scratchSeparate
  have retained := frames (nativeLongPayloadBuffer key size) owned (by change 0 < 3 + (size.natAbs + 1) / 2; omega)
    objectSeparate oldSeparate scratchSeparate
  exact nativeLongFields_live_payload_frame allocations result.allocations heap afterHeap key size digits fields retained.1
    (by intro byte lower upper; exact retained.2 byte ⟨lower, upper⟩)

end LNF.Reducible
