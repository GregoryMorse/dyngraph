module

public import LNF.NativeByteLibraryLifetime
public import LNF.Reducible.SourceNativeGraphCallHistory

public section

/-! SAME existing set malloc/resize/client-call paths have byte-library/
lifetime realization with all bulk events and actual owner changes. A failed
allocation keeps an explicit response before NoMemory/error effects; this is
the represented client payload interface, not complete native call return. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetTableMallocStep_byte_lifetime (malloc : Nat → Option Nat) (slots : Nat)
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations wordHeap outcome afterAllocations after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap := by
  cases step with
  | error failed => exact ⟨heap, [.allocationFailure (slots * 16)], matching.symm, .next (.allocationFailure allocations heap _) (.done allocations heap)⟩
  | success pointer returned allocation =>
    obtain ⟨afterHeap, afterMatching, actual⟩ := nativeWordAllocateStep_byte allocation heap matching
    exact ⟨afterHeap, [.allocate (nativeSetTableBuffer pointer slots)], afterMatching, .next (.allocate actual) (.done _ _)⟩

theorem nativeSetResizeExitStep_byte_lifetime (object original slots : Nat)
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations wordHeap afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap := by
  cases step with
  | embedded same => exact ⟨heap, [], matching.symm, .done allocations heap⟩
  | malloced large release =>
    obtain ⟨afterHeap, afterMatching, actual⟩ := nativeWordReleaseStep_byte valid release heap matching
    exact ⟨afterHeap, [.release (nativeSetTableBuffer original slots)], afterMatching, .next (.release actual) (.done _ _)⟩

theorem nativeSetResizeClientPath_byte_lifetime (object original oldSlots minimum : Nat) (malloc : Nat → Option Nat)
    {choice : NativeSetResizeChoice} {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap}
    (path : NativeSetResizeClientPath object original oldSlots minimum malloc choice allocations wordHeap afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap := by
  cases path with
  | noop memory =>
    obtain ⟨afterHeap, afterMatching, actual⟩ := nativeOwnedMemoryRun_library_lifetime allocations valid memory heap matching
    exact ⟨afterHeap, _, afterMatching, actual⟩
  | memoryError allocation => exact nativeSetTableMallocStep_byte_lifetime malloc _ allocation heap matching
  | smallCopy memory exit | shrink memory exit =>
    obtain ⟨bodyHeap, bodyMatching, actualBody⟩ := nativeOwnedMemoryRun_library_lifetime allocations valid memory heap matching
    obtain ⟨afterHeap, exitEvents, afterMatching, actualExit⟩ := nativeSetResizeExitStep_byte_lifetime object original oldSlots exit valid bodyHeap bodyMatching.symm
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append actualBody actualExit⟩
  | allocated allocation memory exit =>
    obtain ⟨allocatedHeap, allocationEvents, allocatedMatching, actualAllocation⟩ := nativeSetTableMallocStep_byte_lifetime malloc _ allocation heap matching
    have allocatedValid := (nativeByteLibraryLifetimeRun_valid actualAllocation valid heapValid).1
    obtain ⟨bodyHeap, bodyMatching, actualBody⟩ := nativeOwnedMemoryRun_library_lifetime _ allocatedValid memory allocatedHeap allocatedMatching.symm
    obtain ⟨afterHeap, exitEvents, afterMatching, actualExit⟩ := nativeSetResizeExitStep_byte_lifetime object original oldSlots exit allocatedValid bodyHeap bodyMatching.symm
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append (nativeByteLibraryLifetimeRun_append actualAllocation actualBody) actualExit⟩

omit [DecidableEq V] in
theorem nativeSetStoredCallClientPath_byte_lifetime (allocations : List NativeWordBuffer) (wordHeap : NativeWordHeap) (dummy object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (malloc : Nat → Option Nat)
    {adding : Bool} {answer : Nat × Bool} {choice : Option NativeSetResizeChoice} {result : NativeSetResizeDriverResult V}
    (path : NativeSetStoredCallClientPath allocations wordHeap dummy object table state query identity hash malloc adding answer choice result)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = result.heap ∧ NativeByteLibraryLifetimeRun allocations heap events result.allocations afterHeap := by
  cases path with
  | prefixOnly adding answer quiet memory =>
    obtain ⟨afterHeap, afterMatching, actual⟩ := nativeOwnedMemoryRun_library_lifetime allocations valid memory heap matching
    exact ⟨afterHeap, _, afterMatching, actual⟩
  | resize position choice result memory guard minimum selected resize =>
    obtain ⟨prefixHeap, prefixMatching, actualPrefix⟩ := nativeOwnedMemoryRun_library_lifetime allocations valid memory heap matching
    have prefixValid := (nativeByteLibraryLifetimeRun_valid actualPrefix valid heapValid).2
    obtain ⟨afterHeap, resizeEvents, afterMatching, actualResize⟩ := nativeSetResizeClientPath_byte_lifetime object table state.array.entries.length _ malloc resize valid prefixHeap prefixValid prefixMatching.symm
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append actualPrefix actualResize⟩

theorem nativeSetRegistryCall_byte_lifetime (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (object : Nat) (request : NativeSetReceiverRequest V) (registry : NativeSetRegistry V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (valid : NativeWordAllocationsValid registry.allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = result.heap ∧ NativeByteLibraryLifetimeRun registry.allocations heap events result.allocations afterHeap := by
  obtain ⟨table, state, present, receiver, geometry, frames⟩ := call
  obtain ⟨choice, answer, source, probe, path, post, ranges, costs⟩ := receiver
  exact nativeSetStoredCallClientPath_byte_lifetime registry.allocations registry.heap dummy object table state request.query request.identity (hash request.query)
    (request.malloc (nativeSetRegistryReceiver registry table state)) path valid heap heapValid matching

theorem nativeGraphCallStep_byte_lifetime (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (valid : NativeWordAllocationsValid registry.allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations heap events after.allocations afterHeap := by
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    exact nativeSetRegistryCall_byte_lifetime dummy objectValue scratch hash object request.request registry call valid heap heapValid matching

end LNF.Reducible
