module

public import LNF.Reducible.SourceNativeSetIteratorOwner

public section

/-! Client iterator lease retirement removes the actual whole owner and
invalidates its words, retaining all separated receiver fields/owners. This is
the free/lifetime projection, not physical zeroing or native GC/refcount code. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetIteratorRetireRegistry (registry : NativeSetRegistry V) (iterator : Nat) : NativeSetRegistry V :=
  ⟨nativeWordRetireAllocations registry.allocations (nativeSetIteratorBuffer iterator),
    nativeWordRetireHeap registry.heap (nativeSetIteratorBuffer iterator), registry.records⟩

theorem nativeSetIteratorRetireRegistry_release (registry : NativeSetRegistry V) (iterator : Nat)
    (live : nativeSetIteratorBuffer iterator ∈ registry.allocations) :
    NativeWordReleaseStep registry.allocations registry.heap (nativeSetIteratorBuffer iterator)
      (nativeSetIteratorRetireRegistry registry iterator).allocations (nativeSetIteratorRetireRegistry registry iterator).heap :=
  .release registry.allocations registry.heap _ live

theorem nativeSetIteratorRetireRegistry_invalid (registry : NativeSetRegistry V) (iterator : Nat)
    (valid : NativeWordAllocationsValid registry.allocations) (live : nativeSetIteratorBuffer iterator ∈ registry.allocations) :
    ¬ NativeWordOwns (nativeSetIteratorRetireRegistry registry iterator).allocations (nativeSetIteratorBuffer iterator) ∧
      ∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → (nativeSetIteratorRetireRegistry registry iterator).heap address = none :=
  ⟨nativeWordRetireAllocations_not_owns registry.allocations valid _ _ live (nativeWordSubview_refl _) (by change 0 < 6; decide),
    nativeWordRetireHeap_at registry.heap _⟩

theorem nativeSetIteratorRetireRegistry_frame (registry : NativeSetRegistry V) (iterator : Nat) (view : NativeWordBuffer)
    (owned : NativeWordOwns registry.allocations view) (positive : 0 < view.words)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view) :
    NativeWordOwns (nativeSetIteratorRetireRegistry registry iterator).allocations view ∧
      ∀ address, NativeWordMember view address → (nativeSetIteratorRetireRegistry registry iterator).heap address = registry.heap address :=
  ⟨nativeWordRetireAllocations_owns registry.allocations _ view owned positive separate,
    nativeWordRetireHeap_frame registry.heap _ view separate⟩

theorem nativeSetIteratorRetireRegistry_owner (registry : NativeSetRegistry V) (iterator : Nat) (owner : NativeWordBuffer)
    (live : owner ∈ registry.allocations) (positive : 0 < owner.words)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) owner) :
    owner ∈ (nativeSetIteratorRetireRegistry registry iterator).allocations := by
  apply nativeWordRetireAllocations_owner registry.allocations _ owner live
  intro same
  have member := nativeWordAddress_member owner 0 positive
  have retiredMember : NativeWordMember (nativeSetIteratorBuffer iterator) (nativeWordAddress owner 0) := by rw [← same]; exact member
  exact nativeWordBuffersDisjoint_member _ _ separate _ retiredMember member

theorem nativeSetIteratorRetireRegistry_receiver (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (iterator object table : Nat) (state : SourceSetStoredState V)
    (ready : NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver registry table state))
    (protectedIterator : NativeSetClientProtected object table state.array.entries.length scratch (nativeSetIteratorBuffer iterator)) :
    NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver (nativeSetIteratorRetireRegistry registry iterator) table state) := by
  have positive : 0 < (nativeSetTableBuffer table state.array.entries.length).words := by
    have size : 0 < state.array.entries.length := by
      have length : state.array.entries.length = 2 ^ state.array.tableBits := ready.allocation.1
      rw [length]
      exact Nat.two_pow_pos _
    change 0 < 2 * state.array.entries.length
    omega
  have objectFrame := nativeSetIteratorRetireRegistry_frame registry iterator _ ready.storage.1 (by change 0 < 25; decide) protectedIterator.1.symm
  have tableFrame := nativeSetIteratorRetireRegistry_frame registry iterator _ ready.storage.2.1 positive protectedIterator.2.1.symm
  have scratchFrame := nativeSetIteratorRetireRegistry_frame registry iterator _ ready.ranges.2.1 (by change 0 < 16; decide) protectedIterator.2.2.symm
  exact ⟨nativeWordRetireAllocations_valid registry.allocations ready.allocationsValid _, nativeWordRetireHeap_valid registry.heap ready.heapValid _,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue object table state ready.represented objectFrame.2 tableFrame.2,
    ⟨objectFrame.1, tableFrame.1, ready.storage.2.2⟩, ready.countMatch, ready.allocation, ready.metadata,
    ⟨(fun external => ⟨nativeSetIteratorRetireRegistry_owner registry iterator _ (ready.ranges.1 external).1 positive protectedIterator.2.1.symm,
      (ready.ranges.1 external).2⟩), scratchFrame.1, ready.ranges.2.2.1, ready.ranges.2.2.2⟩⟩

variable [DecidableEq V]

theorem nativeSetIteratorRetireRegistry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator : Nat) (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (scratchSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer scratch 8)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorRetireRegistry registry iterator) graph := by
  have scratchFrame := nativeSetIteratorRetireRegistry_frame registry iterator _ ready.scratchOwned (by change 0 < 16; decide) scratchSeparate
  refine ⟨nativeWordRetireAllocations_valid registry.allocations ready.allocations _, nativeWordRetireHeap_valid registry.heap ready.heap _,
    scratchFrame.1, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  exact nativeSetIteratorRetireRegistry_receiver dummy objectValue scratch registry iterator object table state
    (ready.receivers.fields object table state present) (protectedIterator object table state present)

end LNF.Reducible
