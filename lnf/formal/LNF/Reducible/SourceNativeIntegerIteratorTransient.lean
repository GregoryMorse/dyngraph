module

public import LNF.Reducible.SourceNativeIntegerTransientCounter
import LNF.Reducible.SourceNativeSetIteratorReferenceNext

public section

/-! The literal iterator yield derives its returned registered pointer and
current count map. Its actual two-event INCREF creates one live temporary;
byte realization retains persistent initialized slots and derives room.
Full iterator-prefix bank/caller composition remains a separate integration. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerIteratorKeyRead_registered (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table : Nat)
    (objectValue : Nat → Int) (entries : List (PythonSetProbeEntry Int)) (pool : Nat → Prop)
    (represented : NativeSetTableWords heap dummy objectValue table entries) (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length))
    (active : ∀ slot, slot < entries.length → ∀ value pointer cached, sourceSetProbeArray entries slot = .active value pointer cached → pool pointer)
    (position held : Nat) (read : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * position) held)
    (positive : 0 < held) (different : held ≠ dummy) : pool held := by
  have inside : position < entries.length := by have bound := read.inside; change 2 * position < 2 * entries.length at bound; omega
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations heap dummy objectValue table entries represented owned position inside
  have same : pointer = held := Option.some.inj (keyRead.observed.symm.trans read.observed)
  subst pointer
  have nonzero : held ≠ 0 := by omega
  simp only [nativeSetEntryDecode, ite_eq_right nonzero, ite_eq_right different] at decoded
  split at decoded
  · cases decoded
  · exact active position inside _ held _ (Option.some.inj decoded).symm

theorem nativeIntegerIteratorYield_reference_counts (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState Int) (held : Nat)
    (pool : Nat → Prop) (counts : Nat → Nat) (registered : pool held)
    (initial : ∀ pointer, pool pointer → heap pointer = some (counts pointer))
    (separate : ∀ pointer, pool pointer → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeReferenceCountBuffer pointer))
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state (some held) false after result events inspected (some held) deallocate) :
    deallocate = false ∧ ∀ pointer, pool pointer → after pointer = some (nativeIntegerReferenceCounterCounts counts held true pointer) := by
  cases run with
  | yielded guard loads advance reference iteratorSeparate =>
    cases reference with
    | incref count read positive bounded =>
      have member (pointer : Nat) : NativeWordMember (nativeReferenceCountBuffer pointer) pointer := by
        simpa only [nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using nativeWordAddress_member (nativeReferenceCountBuffer pointer) 0 (by change 0 < 1; decide)
      have phaseCount := (nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance _ (separate held registered) held (member held)).trans
        (initial held registered)
      have actualCount := read.observed
      simp only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] at actualCount
      have same := Option.some.inj (actualCount.symm.trans phaseCount)
      refine ⟨rfl, ?_⟩
      intro pointer present
      by_cases equal : pointer = held
      · subst pointer
        simp only [nativeIntegerReferenceCounterCounts, ↓reduceIte, nativeByteCountResult]
        have wide : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
        rw [nativeWordStore_self, Nat.mod_eq_of_lt (Nat.lt_trans bounded wide), same]
      · simp only [nativeIntegerReferenceCounterCounts, ite_eq_right equal]
        exact (nativeWordStore_other _ held pointer _ equal).trans
          ((nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance _ (separate pointer present) pointer (member pointer)).trans (initial pointer present))

theorem nativeIntegerIteratorYield_transient_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (iterator : Nat) (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState Int)
    (pool : Nat → Prop) (counts : Nat → Nat) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) (live : temporary.length ≤ 1)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool counts records objects roots temporary)
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) dummy (nativeLongDecodedValue heap) table state.array.entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (initial : ∀ pointer, pool pointer → nativeAlignedByteWordHeap heap pointer = some (counts pointer))
    (counterSeparate : ∀ pointer, pool pointer → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeReferenceCountBuffer pointer))
    (held : Nat) {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields dummy table state (some held) false after result events inspected (some held) deallocate)
    (slotIterator : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨slot.1, 1⟩)
    (slotCounter : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects → NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap ∧
      pool held ∧ deallocate = false ∧ NativeReferenceSlots allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects) ∧
      NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterCounts counts held true) records objects roots (held :: temporary) ∧
      (∀ pointer, pool pointer → nativeAlignedByteWordHeap afterHeap pointer = some (nativeIntegerReferenceCounterCounts counts held true pointer)) ∧
      (∀ pointer, pool pointer → nativeIntegerReferenceCounterCounts counts held true pointer + 2 < 2 ^ 63) := by
  have returned : ∃ position, 0 < held ∧ held ≠ dummy ∧
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetTableBuffer table state.array.entries.length) (2 * position) held := by
    cases run with
    | yielded guard loads advance reference separate =>
      exact nativeSetIteratorAdvanceRun_return_active allocations _ iterator fields dummy table _ held advance
  obtain ⟨position, positive, different, keyRead⟩ := returned
  have registered := nativeIntegerIteratorKeyRead_registered allocations _ dummy table (nativeLongDecodedValue heap) state.array.entries pool represented tableOwned active
    position held keyRead positive different
  have countsNow := nativeIntegerIteratorYield_reference_counts allocations _ iterator fields dummy table state held pool counts registered initial counterSeparate run
  obtain ⟨afterHeap, aligned, memory⟩ := nativeSetIteratorReferenceNextRun_byte_lifetime allocations valid _ iterator fields dummy table state run heap rfl
  have slotFrame (slot : Nat × Nat) (member : slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects) :
      after slot.1 = nativeAlignedByteWordHeap heap slot.1 := by
    have atSlot : NativeWordMember (⟨slot.1, 1⟩ : NativeWordBuffer) slot.1 := by
      simpa only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] using nativeWordAddress_member (⟨slot.1, 1⟩ : NativeWordBuffer) 0 (by change 0 < 1; decide)
    cases run with
    | yielded guard loads advance reference separate =>
      exact (nativeReferenceCountRun_frame allocations _ held reference _ (slotCounter slot member) slot.1 atSlot).trans
        (nativeSetIteratorAdvanceRun_frame allocations _ iterator fields dummy table _ advance _ (slotIterator slot member) slot.1 atSlot)
  have slots : NativeReferenceSlots allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects) := by
    refine ⟨population.1, ?_⟩
    intro slot member
    have old := population.2 slot member
    refine ⟨old.owned, old.inside, ?_⟩
    simp only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] at old ⊢
    rw [aligned, slotFrame slot member]
    exact old.observed
  have exactCounts := nativeIntegerTransientReferenceMatches_acquire pool counts records objects roots temporary matching held
  have room := nativeIntegerTransientReferenceMatches_room allocations valid afterHeap pool _ records objects roots (held :: temporary) slots exactCounts
    (by simp only [List.length_cons]; omega)
  exact ⟨afterHeap, aligned, memory, registered, countsNow.1, slots, exactCounts, by rw [aligned]; exact countsNow.2, room⟩

end LNF.Reducible
