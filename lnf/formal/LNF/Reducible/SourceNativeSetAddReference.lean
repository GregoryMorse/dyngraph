module

public import LNF.Reducible.SourceNativeGraphIteratorReferenceNext
public import LNF.Reducible.SourceNativeRegistryViewFrame
import LNF.Reducible.SourceNativeSetByteLifetime

public section

/-! Query pre-INCREF precedes SAME represented native add-entry lookup/client
path. Existing key undoes it; insertion and subsequent resize failure retain
it. Comparison-error/callback paths are not modeled by this frozen-key client
lookup and must not be conflated with its allocation failure outcome. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetAddReferenceDisposition where
  | existing
  | inserted
  | allocationFailure

@[expose] def nativeSetAddReferenceOutcome : NativeSetAddReferenceDisposition → Option PythonSetMutationBranch
  | .existing => some .addExisting
  | .inserted => some .addUnused
  | .allocationFailure => none

@[expose] def nativeSetAddReferenceCount (count : Nat) : NativeSetAddReferenceDisposition → Nat
  | .existing => count
  | .inserted | .allocationFailure => count + 1

theorem sourceSetStoredCallRun_add_reference_disposition (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) {before after : SourceSetStoredState V}
    {outcome : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity true before outcome after cost) :
    ∃ disposition, nativeSetAddReferenceOutcome disposition = outcome := by
  cases run with
  | addExisting => exact ⟨.existing, rfl⟩
  | addStay | addResize => exact ⟨.inserted, rfl⟩
  | addMemoryError => exact ⟨.allocationFailure, rfl⟩

omit [DecidableEq V] in
theorem nativeReferenceCountRun_registry_receivers_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat)
    (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (valid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeWordHeapValid registry.heap)
    (object : Nat) {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun registry.allocations registry.heap object adding count after deallocate events)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer object)) :
    NativeSetRegistryReady dummy objectValue scratch (nativeSetIteratorAfterRegistry registry after) := by
  have finalValid := nativeOwnedMemoryRun_heap_valid registry.allocations valid (nativeReferenceCountRun_memory registry.allocations registry.heap object run) heapValid
  refine ⟨?_, ready.separated⟩
  intro peer table state present
  have current := ready.fields peer table state present
  have regions := protectedView peer table state present
  exact ⟨valid, finalValid, nativeSetStoredWords_client_frame registry.heap after dummy objectValue peer table state current.represented
    (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ regions.1.symm)
    (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ regions.2.1.symm),
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

inductive NativeSetRegistryAddReferenceRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (query : V) (identity count : Nat)
    (malloc : NativeSetReceiverState V → Nat → Option Nat) :
    NativeSetAddReferenceDisposition → NativeSetRegistry V → SourceSetCallCost → List NativeOwnedMemoryEvent → List NativeOwnedMemoryEvent → Prop where
  | existing {heldHeap afterCount : NativeWordHeap} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
      {acquireEvents suffix : List NativeOwnedMemoryEvent} :
      NativeReferenceCountRun registry.allocations registry.heap identity true count heldHeap false acquireEvents →
      NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) (some .addExisting) result cost →
      NativeReferenceCountRun result.allocations result.heap identity false (count + 1) afterCount false suffix →
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc .existing
        (nativeSetIteratorAfterRegistry (nativeSetRegistryWrite (nativeSetIteratorAfterRegistry registry heldHeap) object result) afterCount) cost acquireEvents suffix
  | inserted {heldHeap : NativeWordHeap} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent} :
      NativeReferenceCountRun registry.allocations registry.heap identity true count heldHeap false acquireEvents →
      NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) (some .addUnused) result cost →
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc .inserted
        (nativeSetRegistryWrite (nativeSetIteratorAfterRegistry registry heldHeap) object result) cost acquireEvents []
  | allocationFailure {heldHeap : NativeWordHeap} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent} :
      NativeReferenceCountRun registry.allocations registry.heap identity true count heldHeap false acquireEvents →
      NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) none result cost →
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc .allocationFailure
        (nativeSetRegistryWrite (nativeSetIteratorAfterRegistry registry heldHeap) object result) cost acquireEvents []

theorem nativeSetRegistryAddReferenceRun_of_call (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {heldHeap : NativeWordHeap} {acquireEvents : List NativeOwnedMemoryEvent}
    (acquire : NativeReferenceCountRun registry.allocations registry.heap identity true count heldHeap false acquireEvents)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity))
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) outcome result cost) :
    ∃ disposition after suffix, nativeSetAddReferenceOutcome disposition = outcome ∧
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix := by
  obtain ⟨table, state, present, receiver, geometry, frames⟩ := call
  have source := nativeSetReceiverCall_source dummy objectValue object scratch hash ⟨true, query, identity, malloc⟩ _ receiver
  obtain ⟨disposition, outcomeEq⟩ := sourceSetStoredCallRun_add_reference_disposition 16 hash nativeSetHashWord64 _ query identity source
  have actual : NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) (nativeSetAddReferenceOutcome disposition) result cost := by
    rw [outcomeEq]; exact ⟨table, state, present, receiver, geometry, frames⟩
  cases disposition with
  | inserted => exact ⟨.inserted, _, [], outcomeEq, .inserted acquire actual⟩
  | allocationFailure => exact ⟨.allocationFailure, _, [], outcomeEq, .allocationFailure acquire actual⟩
  | existing =>
    have owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity) := by cases acquire with | incref count read => exact read.owned
    have frame := nativeSetRegistryCall_view_frame dummy objectValue scratch hash _ object ⟨true, query, identity, malloc⟩ actual _ owned (by change 0 < 1; decide) protectedView
    have member : NativeWordMember (nativeReferenceCountBuffer identity) identity := by
      simpa [nativeReferenceCountBuffer, nativeWordAddress] using nativeWordAddress_member (nativeReferenceCountBuffer identity) 0 (by change 0 < 1; decide)
    have acquired := nativeReferenceCountRun_result registry.allocations registry.heap identity acquire
    have observed : result.heap identity = some (count + 1) := (frame.2.2 identity member).trans (by simpa [nativeReferenceCountResult, nativeSetIteratorAfterRegistry] using acquired.1)
    have positive : 0 < count := by cases acquire with | incref count read positive => exact positive
    have bounded : count + 1 < 2 ^ 63 := by simpa [nativeReferenceCountResult] using acquired.2.1
    have notLast : count + 1 ≠ 1 := by omega
    have release := nativeReferenceCountRun_exists result.allocations result.heap identity (count + 1) frame.1 observed (by omega) bounded false (by intro impossible; cases impossible)
    have release : NativeReferenceCountRun result.allocations result.heap identity false (count + 1) (nativeWordStore result.heap identity count) false
        [.read (nativeReferenceCountBuffer identity) 0 (count + 1), .write (.store (nativeReferenceCountBuffer identity) 0 count)] := by
      simpa [nativeReferenceCountResult, notLast, Nat.ne_of_gt positive] using release
    exact ⟨.existing, _, _, outcomeEq, .existing acquire actual release⟩

theorem nativeSetRegistryAddReferenceRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (object table : Nat) (state : SourceSetStoredState V)
    (present : registry.records object = some (table, state)) (query : V) (identity count : Nat)
    (malloc : NativeSetReceiverState V → Nat → Option Nat) (valid : NativeSetReceiverRequestValid dummy objectValue hash ⟨true, query, identity, malloc⟩)
    (owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity)) (observed : registry.heap identity = some count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity)) :
    ∃ disposition after cost acquireEvents suffix, NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix := by
  have acquire := nativeReferenceCountRun_exists registry.allocations registry.heap identity count owned observed positive (by omega) true (by intro same; exact bounded)
  have current := ready.fields object table state present
  have heldReady := nativeReferenceCountRun_registry_receivers_ready dummy objectValue scratch registry ready current.allocationsValid current.heapValid identity acquire protectedView
  obtain ⟨outcome, result, cost, call, rest⟩ := nativeSetRegistryCall_exists dummy dummyPositive dummyBound objectValue scratch hash _ heldReady object table state present ⟨true, query, identity, malloc⟩ valid
  obtain ⟨disposition, after, suffix, outcomeEq, actual⟩ := nativeSetRegistryAddReferenceRun_of_call dummy objectValue scratch hash registry object query identity count malloc acquire protectedView call
  exact ⟨disposition, after, cost, _, suffix, actual⟩

theorem nativeSetRegistryAddReferenceRun_client (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {disposition : NativeSetAddReferenceDisposition} {after : NativeSetRegistry V} {cost : SourceSetCallCost} {acquireEvents suffix : List NativeOwnedMemoryEvent}
    (run : NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix) :
    ∃ heldHeap result, NativeReferenceCountRun registry.allocations registry.heap identity true count heldHeap false acquireEvents ∧
      NativeSetRegistryCall dummy objectValue scratch hash object ⟨true, query, identity, malloc⟩ (nativeSetIteratorAfterRegistry registry heldHeap) (nativeSetAddReferenceOutcome disposition) result cost ∧
      after.records = (nativeSetRegistryWrite (nativeSetIteratorAfterRegistry registry heldHeap) object result).records ∧ after.allocations = result.allocations := by
  cases run with
  | existing acquire call release | inserted acquire call | allocationFailure acquire call => exact ⟨_, _, acquire, call, rfl, rfl⟩

theorem nativeSetRegistryAddReferenceRun_reference_effect (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {disposition : NativeSetAddReferenceDisposition} {after : NativeSetRegistry V} {cost : SourceSetCallCost} {acquireEvents suffix : List NativeOwnedMemoryEvent}
    (run : NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity)) :
    NativeWordOwns after.allocations (nativeReferenceCountBuffer identity) ∧ after.heap identity = some (nativeSetAddReferenceCount count disposition) ∧
      acquireEvents.length = 2 ∧ suffix.length = match disposition with | .existing => 2 | .inserted | .allocationFailure => 0 := by
  cases run with
  | existing acquire call release =>
    have owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity) := by cases acquire with | incref count read => exact read.owned
    have frame := nativeSetRegistryCall_view_frame dummy objectValue scratch hash _ object ⟨true, query, identity, malloc⟩ call _ owned (by change 0 < 1; decide) protectedView
    have result := nativeReferenceCountRun_result _ _ identity release
    exact ⟨frame.1, by simpa [nativeReferenceCountResult, nativeSetAddReferenceCount, nativeSetIteratorAfterRegistry] using result.1,
      (nativeReferenceCountRun_result registry.allocations registry.heap identity acquire).2.2.2, result.2.2.2⟩
  | inserted acquire call | allocationFailure acquire call =>
    have owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity) := by cases acquire with | incref count read => exact read.owned
    have frame := nativeSetRegistryCall_view_frame dummy objectValue scratch hash _ object ⟨true, query, identity, malloc⟩ call _ owned (by change 0 < 1; decide) protectedView
    have member : NativeWordMember (nativeReferenceCountBuffer identity) identity := by
      simpa [nativeReferenceCountBuffer, nativeWordAddress] using nativeWordAddress_member (nativeReferenceCountBuffer identity) 0 (by change 0 < 1; decide)
    have result := nativeReferenceCountRun_result registry.allocations registry.heap identity acquire
    exact ⟨frame.1, (frame.2.2 identity member).trans (by simpa [nativeReferenceCountResult, nativeSetIteratorAfterRegistry, nativeSetAddReferenceCount] using result.1), result.2.2.2, rfl⟩

theorem nativeSetRegistryAddReferenceRun_normal_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (valid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeWordHeapValid registry.heap)
    (object : Nat) (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {disposition : NativeSetAddReferenceDisposition} {after : NativeSetRegistry V} {cost : SourceSetCallCost} {acquireEvents suffix : List NativeOwnedMemoryEvent}
    (run : NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity))
    (normal : disposition ≠ .allocationFailure) : NativeSetRegistryReady dummy objectValue scratch after := by
  cases run with
  | allocationFailure => exact False.elim (normal rfl)
  | inserted acquire call =>
    have heldReady := nativeReferenceCountRun_registry_receivers_ready dummy objectValue scratch registry ready valid heapValid identity acquire protectedView
    exact (nativeSetRegistryCall_preserves dummy objectValue scratch hash object _ _ call heldReady).2.1 .addUnused rfl
  | existing acquire call release =>
    have heldReady := nativeReferenceCountRun_registry_receivers_ready dummy objectValue scratch registry ready valid heapValid identity acquire protectedView
    have clientReady := (nativeSetRegistryCall_preserves dummy objectValue scratch hash object _ _ call heldReady).2.1 .addExisting rfl
    have owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity) := by cases acquire with | incref count read => exact read.owned
    have frame := nativeSetRegistryCall_view_frame dummy objectValue scratch hash _ object ⟨true, query, identity, malloc⟩ call _ owned (by change 0 < 1; decide) protectedView
    obtain ⟨table, state, present, receiver, geometry, frames⟩ := call
    obtain ⟨choice, answer, source, probe, path, post, ranges, costs⟩ := receiver
    exact nativeReferenceCountRun_registry_receivers_ready dummy objectValue scratch _ clientReady post.1 post.2.1 identity release frame.2.1

theorem nativeSetRegistryAddReferenceRun_byte_lifetime (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {disposition : NativeSetAddReferenceDisposition} {after : NativeSetRegistry V} {cost : SourceSetCallCost} {acquireEvents suffix : List NativeOwnedMemoryEvent}
    (run : NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix)
    (valid : NativeWordAllocationsValid registry.allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap := by
  cases run with
  | inserted acquire call | allocationFailure acquire call =>
    obtain ⟨heldHeap, heldMatching, actualPrefix⟩ := nativeOwnedMemoryRun_library_lifetime registry.allocations valid (nativeReferenceCountRun_memory registry.allocations registry.heap identity acquire) heap matching
    have heldValid := (nativeByteLibraryLifetimeRun_valid actualPrefix valid heapValid).2
    obtain ⟨afterHeap, callEvents, afterMatching, actualCall⟩ := nativeSetRegistryCall_byte_lifetime dummy objectValue scratch hash object _ _ call valid heldHeap heldValid heldMatching.symm
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append actualPrefix actualCall⟩
  | existing acquire call release =>
    obtain ⟨heldHeap, heldMatching, actualPrefix⟩ := nativeOwnedMemoryRun_library_lifetime registry.allocations valid (nativeReferenceCountRun_memory registry.allocations registry.heap identity acquire) heap matching
    have heldValid := (nativeByteLibraryLifetimeRun_valid actualPrefix valid heapValid).2
    obtain ⟨clientHeap, callEvents, clientMatching, actualCall⟩ := nativeSetRegistryCall_byte_lifetime dummy objectValue scratch hash object _ _ call valid heldHeap heldValid heldMatching.symm
    have clientValid := (nativeByteLibraryLifetimeRun_valid actualCall valid heldValid).1
    obtain ⟨afterHeap, afterMatching, actualSuffix⟩ := nativeOwnedMemoryRun_library_lifetime _ clientValid (nativeReferenceCountRun_memory _ _ identity release) clientHeap clientMatching.symm
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append (nativeByteLibraryLifetimeRun_append actualPrefix actualCall) actualSuffix⟩

theorem nativeSetRegistryAddReference_byte_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (object table : Nat) (state : SourceSetStoredState V)
    (present : registry.records object = some (table, state)) (query : V) (identity count : Nat)
    (malloc : NativeSetReceiverState V → Nat → Option Nat) (valid : NativeSetReceiverRequestValid dummy objectValue hash ⟨true, query, identity, malloc⟩)
    (owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity)) (observed : registry.heap identity = some count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity))
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ disposition after cost acquireEvents suffix afterHeap byteEvents,
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix ∧
      NativeWordOwns after.allocations (nativeReferenceCountBuffer identity) ∧ after.heap identity = some (nativeSetAddReferenceCount count disposition) ∧
      NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap ∧ nativeAlignedByteWordHeap afterHeap = after.heap ∧
      (disposition ≠ .allocationFailure → NativeSetRegistryReady dummy objectValue scratch after) := by
  obtain ⟨disposition, after, cost, acquireEvents, suffix, actual⟩ := nativeSetRegistryAddReferenceRun_exists dummy dummyPositive dummyBound objectValue scratch hash registry ready object table state present query identity count malloc valid owned observed positive bounded protectedView
  have initial := ready.fields object table state present
  obtain ⟨afterHeap, byteEvents, afterMatching, memory⟩ := nativeSetRegistryAddReferenceRun_byte_lifetime dummy objectValue scratch hash registry object query identity count malloc actual initial.allocationsValid heap heapValid matching
  have result := nativeSetRegistryAddReferenceRun_reference_effect dummy objectValue scratch hash registry object query identity count malloc actual protectedView
  exact ⟨disposition, after, cost, acquireEvents, suffix, afterHeap, byteEvents, actual, result.1, result.2.1, memory, afterMatching,
    nativeSetRegistryAddReferenceRun_normal_ready dummy objectValue scratch hash registry ready initial.allocationsValid initial.heapValid object query identity count malloc actual protectedView⟩

end LNF.Reducible
