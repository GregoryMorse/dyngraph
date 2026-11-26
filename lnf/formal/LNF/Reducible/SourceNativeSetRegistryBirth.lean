module

public import LNF.Reducible.SourceNativeSetRegistry
import LNF.Reducible.SourceNativeSetReceiverBirth

public section

/-! A primitive fresh object payload is allocated before the literal minimum
reset and registry insertion. Every old receiver is framed on the SAME heap.
Freshness and live ranges are primitive provenance, not wanted final fields.
Object type/refcount/GC allocation and native dictionary assignment stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetObjectFresh (allocations : List NativeWordBuffer) (object : Nat) : Prop :=
  NativeWordBufferValid (nativeSetObjectBuffer object) ∧
    ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) owner

theorem nativeSetObjectFresh_view (allocations : List NativeWordBuffer) (object : Nat)
    (fresh : NativeSetObjectFresh allocations object) (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) :
    NativeWordBuffersDisjoint (nativeSetObjectBuffer object) view := by
  obtain ⟨owner, live, subview⟩ := owned
  exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview (fresh.2 owner live)

@[expose] def nativeSetRegistryBirth (registry : NativeSetRegistry V) (object : Nat) : NativeSetRegistry V :=
  ⟨nativeSetObjectBuffer object :: registry.allocations,
    nativeSetResetMin8 (nativeWordAllocateHeap registry.heap (nativeSetObjectBuffer object)) object,
    fun other => if other = object then some (object + 64, sourceSetStoredBirth) else registry.records other⟩

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_self (registry : NativeSetRegistry V) (object : Nat) :
    (nativeSetRegistryBirth registry object).records object = some (object + 64, sourceSetStoredBirth) := by simp [nativeSetRegistryBirth]

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_other (registry : NativeSetRegistry V) (object other : Nat) (different : other ≠ object) :
    (nativeSetRegistryBirth registry object).records other = registry.records other := by simp [nativeSetRegistryBirth, different]

omit [DecidableEq V] in
theorem nativeSetRegistryFresh_absent (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) :
    registry.records object = none := by
  cases present : registry.records object with
  | none => rfl
  | some record =>
    rcases record with ⟨table, state⟩
    have peer := ready.fields object table state present
    have impossible := nativeSetObjectFresh_view registry.allocations object fresh _ peer.storage.1
    change object + 200 ≤ object ∨ object + 200 ≤ object at impossible
    omega

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_owned_frame (registry : NativeSetRegistry V) (object : Nat)
    (fresh : NativeSetObjectFresh registry.allocations object) (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) :
    NativeWordOwns (nativeSetRegistryBirth registry object).allocations view ∧
      ∀ address, NativeWordMember view address → (nativeSetRegistryBirth registry object).heap address = registry.heap address := by
  refine ⟨nativeWordOwns_cons registry.allocations view _ owned, ?_⟩
  intro address member
  exact (nativeSetResetMin8_frame _ object view (nativeSetObjectFresh_view registry.allocations object fresh view owned) address member).trans
    (nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ view fresh.2 owned address member)

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_peer_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (allocationsValid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeWordHeapValid registry.heap)
    (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) (other table : Nat) (state : SourceSetStoredState V)
    (ready : NativeSetReceiverReady dummy objectValue other scratch (nativeSetRegistryReceiver registry table state)) :
    NativeSetReceiverReady dummy objectValue other scratch (nativeSetRegistryReceiver (nativeSetRegistryBirth registry object) table state) := by
  have valid := nativeWordAllocationsValid_cons registry.allocations allocationsValid _ fresh.1 fresh.2
  have initialized := nativeWordAllocateHeap_valid registry.heap heapValid (nativeSetObjectBuffer object)
  have finalHeap := nativeSetResetMin8_heap_valid _ valid _ initialized object (nativeWordOwns_fresh registry.allocations _)
  have objectFrame := nativeSetRegistryBirth_owned_frame registry object fresh _ ready.storage.1
  have tableFrame := nativeSetRegistryBirth_owned_frame registry object fresh _ ready.storage.2.1
  refine ⟨valid, finalHeap,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue other table state ready.represented objectFrame.2 tableFrame.2,
    ⟨objectFrame.1, tableFrame.1, ready.storage.2.2⟩, ready.countMatch, ready.allocation, ready.metadata, ?_⟩
  exact ⟨(fun external => ⟨List.mem_cons_of_mem _ (ready.ranges.1 external).1, (ready.ranges.1 external).2⟩),
    nativeWordOwns_cons registry.allocations _ _ ready.ranges.2.1, ready.ranges.2.2.1, ready.ranges.2.2.2⟩

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (allocationsValid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeWordHeapValid registry.heap)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (scratchOwned : NativeWordOwns registry.allocations (nativeSetTableBuffer scratch 8))
    (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) :
    NativeSetRegistryReady dummy objectValue scratch (nativeSetRegistryBirth registry object) := by
  have valid := nativeWordAllocationsValid_cons registry.allocations allocationsValid _ fresh.1 fresh.2
  have initialized := nativeWordAllocateHeap_valid registry.heap heapValid (nativeSetObjectBuffer object)
  have newborn : NativeSetReceiverReady dummy objectValue object scratch
      (nativeSetRegistryReceiver (nativeSetRegistryBirth registry object) (object + 64) sourceSetStoredBirth) :=
    nativeSetReceiverBirth_ready _ valid _ initialized dummy objectValue object scratch (nativeWordOwns_fresh registry.allocations _)
      (nativeWordOwns_cons registry.allocations _ _ scratchOwned) (nativeSetObjectFresh_view registry.allocations object fresh _ scratchOwned)
  have forward : ∀ other table state, registry.records other = some (table, state) →
      NativeSetOtherReceiverSeparated object (object + 64) 8 scratch other table state.array.entries.length := by
    intro other table state present
    have peer := ready.fields other table state present
    have objectSeparate := nativeSetObjectFresh_view registry.allocations object fresh _ peer.storage.1
    have tableSeparate := nativeSetObjectFresh_view registry.allocations object fresh _ peer.storage.2.1
    exact ⟨⟨objectSeparate, nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) objectSeparate,
        peer.ranges.2.2.1.symm⟩,
      ⟨tableSeparate, nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) tableSeparate,
        peer.ranges.2.2.2.symm⟩⟩
  refine ⟨?_, ?_⟩
  · intro other table state present
    by_cases selected : other = object
    · subst other
      rw [nativeSetRegistryBirth_self] at present
      have same := Option.some.inj present
      cases same
      exact newborn
    · rw [nativeSetRegistryBirth_other registry object other selected] at present
      exact nativeSetRegistryBirth_peer_ready dummy objectValue scratch registry allocationsValid heapValid object fresh other table state (ready.fields other table state present)
  · intro left leftTable leftState right rightTable rightState leftPresent rightPresent different
    by_cases leftSelected : left = object
    · subst left
      rw [nativeSetRegistryBirth_self] at leftPresent
      have same := Option.some.inj leftPresent
      cases same
      rw [nativeSetRegistryBirth_other registry object right (Ne.symm different)] at rightPresent
      exact forward right rightTable rightState rightPresent
    · rw [nativeSetRegistryBirth_other registry object left leftSelected] at leftPresent
      by_cases rightSelected : right = object
      · subst right
        rw [nativeSetRegistryBirth_self] at rightPresent
        have same := Option.some.inj rightPresent
        cases same
        exact nativeSetOtherReceiverSeparated_reverse object (object + 64) 8 scratch left leftTable leftState.array.entries.length
          (forward left leftTable leftState leftPresent) newborn.ranges.2.2.1 newborn.ranges.2.2.2
      · rw [nativeSetRegistryBirth_other registry object right rightSelected] at rightPresent
        exact ready.separated left leftTable leftState right rightTable rightState leftPresent rightPresent different

omit [DecidableEq V] in
theorem nativeSetRegistryBirth_trace (registry : NativeSetRegistry V) (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) :
    NativeWordAllocateStep registry.allocations registry.heap (nativeSetObjectBuffer object)
      (nativeSetRegistryBirth registry object).allocations (nativeWordAllocateHeap registry.heap (nativeSetObjectBuffer object)) ∧
    NativeOwnedWordRun (nativeSetRegistryBirth registry object).allocations (nativeSetResetMin8_events object)
      (nativeWordAllocateHeap registry.heap (nativeSetObjectBuffer object)) (nativeSetRegistryBirth registry object).heap :=
  ⟨.allocate registry.allocations registry.heap _ fresh.1 fresh.2,
    nativeSetResetMin8_owned _ _ object (nativeWordOwns_fresh registry.allocations _)⟩

end LNF.Reducible
