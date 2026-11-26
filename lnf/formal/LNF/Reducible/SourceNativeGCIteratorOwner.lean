module

public import LNF.Reducible.SourceNativeGCIteratorPrefix

public section

/-! SAME field rows retain the WHOLE eight-word GC owner, and frame its two
prefix words while client fields advance. Mapped source clients are protected
from the entire physical range, not merely the borrowed six-word payload.
This client footprint proof does not certify callback/collector effects. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeGCIteratorProtected (scratch : Nat) (registry : NativeSetRegistry V) (gcBase : Nat) : Prop :=
  ∀ object table state, registry.records object = some (table, state) →
    NativeSetClientProtected object table state.array.entries.length scratch (nativeGCAllocationBuffer gcBase 6)

theorem nativeGCIteratorPrefixRegistry_whole_protected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (gcBase : Nat) (fresh : NativeGCIteratorFresh registry.allocations gcBase) :
    NativeGCIteratorProtected scratch (nativeGCIteratorPrefixRegistry registry gcBase) gcBase := by
  intro object table state present
  have current := ready.receivers.fields object table state present
  exact ⟨(nativeGCIteratorFresh_view registry.allocations gcBase fresh _ current.storage.1).symm,
    (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ current.storage.2.1).symm,
    (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ ready.scratchOwned).symm⟩

omit [DecidableEq V] in
theorem nativeGCIteratorProtected_client (scratch : Nat) (registry : NativeSetRegistry V) (gcBase : Nat)
    (protectedGC : NativeGCIteratorProtected scratch registry gcBase) :
    NativeSetIteratorProtected scratch registry (nativeGCObjectAddress gcBase) := by
  intro object table state present
  have regions := protectedGC object table state present
  exact ⟨nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) regions.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) regions.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) regions.2.2⟩

theorem nativeSetRegistryCall_gc_iterator_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (request : NativeSetReceiverRequest V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (gcBase : Nat) (live : nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations)
    (protectedGC : NativeGCIteratorProtected scratch registry gcBase) :
    nativeGCAllocationBuffer gcBase 6 ∈ result.allocations ∧ NativeGCIteratorProtected scratch (nativeSetRegistryWrite registry object result) gcBase ∧
      ∀ address, NativeWordMember (nativeGCAllocationBuffer gcBase 6) address → result.heap address = registry.heap address := by
  have owned : NativeWordOwns registry.allocations (nativeGCAllocationBuffer gcBase 6) := ⟨_, live, nativeWordSubview_refl _⟩
  obtain ⟨table, state, present, receiverCall, geometry, frames⟩ := call
  have regions := protectedGC object table state present
  have frame := frames _ owned (by change 0 < 2 + 6; decide) regions
  obtain ⟨choice, answer, source, native, path, post, ranges, costs⟩ := receiverCall
  have retained := nativeSetStoredCallClientPath_keeps_owner registry.allocations registry.heap dummy object table state request.query request.identity (hash request.query)
    (request.malloc (nativeSetRegistryReceiver registry table state)) path _ live (by change 0 < 2 + 6; decide) regions.2.1.symm
  refine ⟨retained, ?_, frame.2⟩
  intro peer peerTable peerState peerPresent
  by_cases selected : peer = object
  · subst peer
    rw [nativeSetRegistryWrite_self] at peerPresent
    have same := Option.some.inj peerPresent
    cases same
    exact ⟨regions.1, nativeSetCurrentTableGeometry_disjoint registry.allocations object table state.array.entries.length result geometry _ owned regions.1 regions.2.1, regions.2.2⟩
  · rw [nativeSetRegistryWrite_other registry object peer result selected] at peerPresent
    exact protectedGC peer peerTable peerState peerPresent

theorem nativeGraphCallStep_gc_iterator_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (gcBase : Nat) (live : nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations)
    (protectedGC : NativeGCIteratorProtected scratch registry gcBase) :
    nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧ NativeGCIteratorProtected scratch after gcBase ∧
      ∀ address, NativeWordMember (nativeGCAllocationBuffer gcBase 6) address → after.heap address = registry.heap address := by
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    exact nativeSetRegistryCall_gc_iterator_owner dummy objectValue scratch hash registry object request.request call gcBase live protectedGC

theorem nativeGraphIteratorRowRun_gc_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (gcBase object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc (nativeGCObjectAddress gcBase) object table state entries fields registry graph events after result resultFields failed slots reads costs) :
    nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations → NativeGCIteratorProtected scratch registry gcBase →
      nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧ NativeGCIteratorProtected scratch after gcBase := by
  induction run with
  | done => intro live protectedGC; exact ⟨live, protectedGC⟩
  | error found scan step =>
    intro live protectedGC
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact ⟨retained.1, retained.2.1⟩
  | next found scan step tail ih =>
    intro live protectedGC
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact ih retained.1 retained.2.1

theorem nativeGraphIteratorRowRun_gc_prefix (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (gcBase object table next previous : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc (nativeGCObjectAddress gcBase) object table state entries fields registry graph events after result resultFields failed slots reads costs) :
    nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations → NativeGCIteratorProtected scratch registry gcBase →
      NativeGCWords registry.heap gcBase next previous → NativeGCWords after.heap gcBase next previous := by
  have separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer (nativeGCObjectAddress gcBase)) (nativeGCPrefixBuffer gcBase) :=
    (nativeGCPrefix_object_disjoint gcBase 6).symm
  have memberZero : NativeWordMember (nativeGCAllocationBuffer gcBase 6) gcBase := nativeWordAddress_member _ 0 (by change 0 < 2 + 6; decide)
  have memberOne : NativeWordMember (nativeGCAllocationBuffer gcBase 6) (gcBase + 8) := nativeWordAddress_member _ 1 (by change 1 < 2 + 6; decide)
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro live protectedGC words
    have frame := nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _ separate
    exact ⟨(frame gcBase (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans words.1,
      (frame (gcBase + 8) (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans words.2⟩
  | error found scan step =>
    intro live protectedGC words
    have frame := nativeSetIteratorNextRun_frame _ _ (nativeGCObjectAddress gcBase) _ dummy objectValue table state scan _ separate
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact ⟨(retained.2.2 gcBase memberZero).trans ((frame gcBase (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans words.1),
      (retained.2.2 (gcBase + 8) memberOne).trans ((frame (gcBase + 8) (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans words.2)⟩
  | next found scan step tail ih =>
    intro live protectedGC words
    have frame := nativeSetIteratorNextRun_frame _ _ (nativeGCObjectAddress gcBase) _ dummy objectValue table state scan _ separate
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact ih retained.1 retained.2.1
      ⟨(retained.2.2 gcBase memberZero).trans ((frame gcBase (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans words.1),
        (retained.2.2 (gcBase + 8) memberOne).trans ((frame (gcBase + 8) (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans words.2)⟩

end LNF.Reducible
