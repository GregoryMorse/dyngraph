module

public import LNF.Reducible.SourceNativeGCBytePrologueFrame
public import LNF.Reducible.SourceNativeSetIteratorOwnedAcquire

public section

/-! SAME GC allocation/count/guard then static header, set INCREF and fields.
Only the actual false guard continues. NULL and TRUE retain explicit pending
error/collector handoffs. Fields initialized is BEFORE GC_TRACK/native return;
there is no second six-word allocation and no empty collector substitution. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGCIteratorAcquireOutcome where
  | allocationError
  | collectorHandoff (iterator : Nat)
  | fieldsInitialized (iterator : Nat)

inductive NativeGCIteratorByteAcquireRun (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat) :
    NativeSetRegistry V → NativeByteHeap → NativeGCIteratorAcquireOutcome → NativeSetRegistry V → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | error {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {events : List NativeByteMemoryEvent} :
      NativeGCIteratorBytePrologueRun malloc addresses values registry heap none after afterHeap none events →
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap .allocationError after afterHeap events
  | collector {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent} :
      NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap (some true) events →
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.collectorHandoff iterator) after afterHeap events
  | initialized {registry prologueAfter : NativeSetRegistry V} {heap prologueHeap afterHeap : NativeByteHeap} {iterator : Nat}
      {prologueEvents : List NativeByteMemoryEvent} {bodyEvents : List NativeOwnedMemoryEvent} :
      NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) prologueAfter prologueHeap (some false) prologueEvents →
      NativeSetIteratorOwnedAcquireRun prologueAfter.allocations prologueAfter.heap iterator object used count type
        (nativeAlignedByteWordHeap afterHeap) bodyEvents →
      NativeOwnedByteRun prologueAfter.allocations (nativeScalarWordTraceBytes bodyEvents) prologueHeap afterHeap →
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator)
        (nativeSetIteratorAfterRegistry prologueAfter (nativeAlignedByteWordHeap afterHeap)) afterHeap
        (prologueEvents ++ nativeScalarWordTraceBytes bodyEvents)

theorem nativeGCIteratorFalsePrologue_acquire_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (type flags : Nat) (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type))
    (flagsWord : registry.heap (type + 168) = some flags) (staticType : flags &&& (2 ^ 9) = 0)
    (countTypeSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨type, 176⟩)
    {prologueAfter : NativeSetRegistry V} {prologueHeap : NativeByteHeap} {iterator : Nat} {prologueEvents : List NativeByteMemoryEvent}
    (prologue : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) prologueAfter prologueHeap (some false) prologueEvents) :
    ∃ after afterHeap events, NativeGCIteratorByteAcquireRun malloc addresses values object state.metadata.used count type
      registry heap (.fieldsInitialized iterator) after afterHeap events := by
  have post := nativeGCIteratorBytePrologueRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount prologue
  obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorBytePrologueRun_fresh_allocation malloc addresses values prologue
  have iteratorOwned : NativeWordOwns prologueAfter.allocations (nativeSetIteratorBuffer iterator) := by
    rw [allocations, sameIterator]
    exact nativeWordOwns_subview _ _ _ (nativeWordOwns_fresh registry.allocations _) (nativeGCIterator_allocation_subview gcBase)
  have protectedGC : NativeGCIteratorProtected scratch prologueAfter gcBase := by
    intro peer peerTable peerState current
    rw [post.2.2.1] at current
    exact nativeGCIteratorPrefixRegistry_whole_protected dummy objectValue scratch hash registry graph ready gcBase fresh peer peerTable peerState current
  have protectedIterator : NativeSetIteratorProtected scratch prologueAfter iterator := by
    rw [sameIterator]
    exact nativeGCIteratorProtected_client scratch prologueAfter gcBase protectedGC
  have typeFrame := nativeGCIteratorBytePrologueRun_owned_frame malloc addresses values prologue (nativeTypePrefixBuffer type) typeOwned countTypeSeparate
  have current := ready.receivers.fields object table state present
  have objectFrame := nativeGCIteratorBytePrologueRun_owned_frame malloc addresses values prologue (nativeSetObjectBuffer object) current.storage.1
    (protectedCount.2 object table state present).1
  have typeSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_header_subview gcBase) (nativeWordSubview_refl _)
    (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ typeOwned)
  have continuingPresent : prologueAfter.records object = some (table, state) := by rw [post.2.2.1]; exact present
  obtain ⟨afterWord, bodyEvents, body⟩ := nativeSetIteratorOwnedAcquireRun_exists dummy objectValue scratch hash prologueAfter graph post.1
    iterator object table state continuingPresent iteratorOwned protectedIterator count
    ((objectFrame.2 object (nativeWordAddress_member _ 0 (by change 0 < 25; decide))).trans observed) positive incrementBound type flags typeFrame.1
    ((typeFrame.2 (type + 168) (nativeWordAddress_member _ 21 (by change 21 < 22; decide))).trans flagsWord) staticType (by simpa only [sameIterator] using typeSeparate)
  have byteBody : NativeSetIteratorOwnedAcquireRun prologueAfter.allocations (nativeAlignedByteWordHeap prologueHeap)
      iterator object state.metadata.used count type afterWord bodyEvents := by rw [← post.2.1]; exact body
  obtain ⟨afterHeap, matching, actual, length⟩ := nativeSetIteratorOwnedAcquireRun_byte prologueAfter.allocations post.1.allocations prologueHeap
    iterator object state.metadata.used count type byteBody
  exact ⟨_, afterHeap, _, .initialized prologue (by rw [matching]; exact body) actual⟩

theorem nativeGCIteratorByteAcquireRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap) (valid : NativeByteHeapValid heap)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (provenance : NativeGCIteratorMallocProvenance malloc)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (fields : NativeGCControlFields registry.allocations heap addresses values)
    (separate : NativeGCCountSeparated addresses) (bounded : values.count + 1 < 2 ^ 31)
    (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (type flags : Nat) (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type))
    (flagsWord : registry.heap (type + 168) = some flags) (staticType : flags &&& (2 ^ 9) = 0)
    (countTypeSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨type, 176⟩) :
    ∃ outcome after afterHeap events, NativeGCIteratorByteAcquireRun malloc addresses values object state.metadata.used count type registry heap outcome after afterHeap events := by
  obtain ⟨answer, after, afterHeap, collect, events, prologue⟩ := nativeGCIteratorBytePrologueRun_exists malloc provenance registry heap matching ready.allocations addresses values fields separate bounded
  cases answer with
  | none =>
    cases prologue with
    | error registry initial => exact ⟨_, _, _, _, .error (.error registry heap initial)⟩
  | some iterator =>
    cases collect with
    | none => cases prologue
    | some requested =>
      cases requested with
      | true => exact ⟨_, _, _, _, .collector prologue⟩
      | false =>
        obtain ⟨finalRegistry, finalHeap, finalEvents, run⟩ := nativeGCIteratorFalsePrologue_acquire_exists dummy objectValue scratch hash registry graph ready heap valid
          malloc addresses values protectedCount object table state present count observed positive incrementBound type flags typeOwned flagsWord staticType countTypeSeparate prologue
        exact ⟨_, finalRegistry, finalHeap, finalEvents, run⟩

theorem nativeGCIteratorByteAcquireRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {outcome : NativeGCIteratorAcquireOutcome} {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object state.metadata.used count type registry heap outcome after afterHeap events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧ after.heap = nativeAlignedByteWordHeap afterHeap ∧
      after.records = registry.records ∧ events.length ≤ 21 ∧
      (∀ iterator, outcome = .fieldsInitialized iterator → NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
        after.heap object = some (count + 1) ∧ NativeObjectHeaderWords after.heap iterator 1 type) := by
  cases run with
  | error prologue | collector prologue =>
    have post := nativeGCIteratorBytePrologueRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount prologue
    exact ⟨post.1, post.2.1, post.2.2.1, by omega, by intro iterator impossible; cases impossible⟩
  | initialized prologue body actual =>
    rename_i prologueAfter prologueHeap iterator prologueEvents bodyEvents
    have post := nativeGCIteratorBytePrologueRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount prologue
    obtain ⟨gcBase, sameIterator, live, protectedGC⟩ := nativeGCIteratorBytePrologueRun_whole_protected dummy objectValue scratch hash registry graph ready malloc addresses values prologue
    have protectedIterator : NativeSetIteratorProtected scratch prologueAfter iterator := by
      rw [sameIterator]
      exact nativeGCIteratorProtected_client scratch prologueAfter gcBase protectedGC
    have continuingPresent : prologueAfter.records object = some (table, state) := by rw [post.2.2.1]; exact present
    have bodyPost := nativeSetIteratorOwnedAcquireRun_post dummy objectValue scratch hash prologueAfter graph post.1 iterator object table count type state continuingPresent protectedIterator body
    have memory := nativeSetIteratorOwnedAcquireRun_memory _ _ iterator object state.metadata.used count type body
    have length := (nativeScalarWordTraceBytes_length bodyEvents memory.2.1).trans memory.2.2
    exact ⟨bodyPost.1, rfl, post.2.2.1, by simp only [List.length_append]; omega,
      by intro other same; cases same; exact bodyPost.2⟩

omit [DecidableEq V] in
theorem nativeGCIteratorByteAcquireRun_initialized_memory (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) after afterHeap events) :
    ∃ owner allocatedHeap, NativeByteAllocateStep registry.allocations heap owner after.allocations allocatedHeap ∧
      NativeOwnedByteRun after.allocations events allocatedHeap afterHeap := by
  cases run with
  | initialized prologue body actual =>
    obtain ⟨owner, allocatedHeap, allocate, initial⟩ := nativeGCIteratorBytePrologueRun_memory malloc addresses values prologue
    exact ⟨owner, allocatedHeap, allocate, nativeOwnedByteRun_append _ initial actual⟩

theorem nativeGCIteratorByteAcquireRun_initialized_gc (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    (countOwned : NativeByteOwns registry.allocations ⟨addresses.count, 4⟩)
    (object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object state.metadata.used count type registry heap (.fieldsInitialized iterator) after afterHeap events) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
      NativeGCWords after.heap gcBase 0 0 ∧ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeGCIteratorProtected scratch after gcBase := by
  cases run with
  | initialized prologue body actual =>
    rename_i prologueAfter prologueHeap prologueEvents bodyEvents
    obtain ⟨gcBase, sameIterator, live, words, owned⟩ := nativeGCIteratorBytePrologueRun_gc_owner_prefix malloc addresses values countOwned prologue
    obtain ⟨protectedBase, sameProtected, protectedLive, protectedGC⟩ := nativeGCIteratorBytePrologueRun_whole_protected dummy objectValue scratch hash registry graph ready malloc addresses values prologue
    have sameBase : protectedBase = gcBase := by unfold nativeGCObjectAddress at sameIterator sameProtected; omega
    subst protectedBase
    have records : prologueAfter.records = registry.records := by
      cases prologue with
      | allocated initial control => cases initial; rfl
    have current : prologueAfter.records object = some (table, state) := by rw [records]; exact present
    have regions := protectedGC object table state current
    have referenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object)
      (nativeGCPrefixBuffer_allocation_subview gcBase 6) regions.1
    have iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeGCPrefixBuffer gcBase) := by
      rw [sameIterator]
      exact (nativeGCPrefix_object_disjoint gcBase 6).symm
    have first := nativeSetIteratorOwnedAcquireRun_frame _ _ iterator object state.metadata.used count type body _ iteratorSeparate referenceSeparate gcBase
      (nativeWordAddress_member _ 0 (by change 0 < 2; decide))
    have second := nativeSetIteratorOwnedAcquireRun_frame _ _ iterator object state.metadata.used count type body _ iteratorSeparate referenceSeparate (gcBase + 8)
      (nativeWordAddress_member _ 1 (by change 1 < 2; decide))
    exact ⟨gcBase, sameIterator, live, ⟨first.trans words.1, second.trans words.2⟩, owned, protectedGC⟩

omit [DecidableEq V] in
theorem nativeGCIteratorByteAcquireRun_branch_decision (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {outcome : NativeGCIteratorAcquireOutcome} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap outcome after afterHeap events) :
    (∀ iterator, outcome = .collectorHandoff iterator → nativeGCCollectionRequested { values with count := values.count + 1 }) ∧
      (∀ iterator, outcome = .fieldsInitialized iterator → ¬ nativeGCCollectionRequested { values with count := values.count + 1 }) := by
  cases run with
  | error prologue =>
    constructor
    · intro iterator impossible; cases impossible
    · intro iterator impossible; cases impossible
  | collector prologue =>
    cases prologue with
    | allocated initial control =>
      have decision := (nativeGCAllocationControlRun_decision _ _ addresses values control).1
      constructor
      · intro iterator same; exact decision.mp rfl
      · intro iterator impossible; cases impossible
  | initialized prologue body actual =>
    cases prologue with
    | allocated initial control =>
      have decision := (nativeGCAllocationControlRun_decision _ _ addresses values control).1
      constructor
      · intro iterator impossible; cases impossible
      · intro iterator same requested
        have impossible := decision.mpr requested
        cases impossible

end LNF.Reducible
