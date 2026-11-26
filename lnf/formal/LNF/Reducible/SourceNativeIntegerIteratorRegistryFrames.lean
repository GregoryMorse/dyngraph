module

public import LNF.Reducible.SourceNativeIntegerTransientIndependentQueryHandoff
import LNF.Reducible.SourceNativeGraphIteratorReferenceNext

public section

/-! Ordinary whole iterator versus payload/type/shared, receiver and root
ranges derive actual yielded-run word frames. Raw table reads derive actual
persistent held-key ownership and transport the physical cursor decoder. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerIteratorRegistryGeometry (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (roots : List (Nat × Nat)) (iterator : Nat) : Prop where
  bank : NativeIntegerIteratorBankGeometry p pool iterator
  receivers : ∀ object table state, records object = some (table, state) →
    NativeSetClientProtected object table state.array.entries.length scratch (nativeSetIteratorBuffer iterator)
  roots : ∀ slot, slot ∈ roots → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨slot.1, 1⟩

theorem nativeIntegerIteratorRegistryGeometry_slots (p : NativeIntegerProbeParameters) (scratch : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (iterator : Nat)
    (geometry : NativeIntegerIteratorRegistryGeometry p scratch pool records roots iterator) :
    ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨slot.1, 1⟩ := by
  intro slot member
  rcases List.mem_append.mp member with root | key
  · exact geometry.roots slot root
  · obtain ⟨object, table, state, objectMember, present, currentSlot⟩ :=
      nativeIntegerRegistryReferenceSlots_member records objects slot key
    exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeSetReferenceSlots_subviews table state.array.entries slot currentSlot)
      (geometry.receivers object table state present).2.1.symm

theorem nativeIntegerIteratorYield_word_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState Int) (held : Nat)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state (some held) false after result events inspected (some held) deallocate)
    (kept : NativeWordBuffer) (iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) kept)
    (counterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) kept) :
    ∀ address, NativeWordMember kept address → after address = heap address := by
  cases run with
  | yielded guard loads advance reference separate =>
    intro address member
    exact (nativeReferenceCountRun_frame allocations _ held reference kept counterSeparate address member).trans
      (nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance kept iteratorSeparate address member)

theorem nativeSetReferenceSlots_active_member (table : Nat) (entries : List (PythonSetProbeEntry Int)) (position : Nat)
    (inside : position < entries.length) (value : Int) (pointer : Nat) (cached : Int)
    (active : sourceSetProbeArray entries position = .active value pointer cached) :
    (nativeSetKeyAddress table position, pointer) ∈ nativeSetReferenceSlots table entries := by
  have entry : entries[position] = .active value pointer cached := by
    simpa only [sourceSetProbeArray, List.getElem?_eq_getElem inside, Option.getD_some] using active
  apply List.mem_filterMap.mpr
  refine ⟨(.active value pointer cached, position), ?_, rfl⟩
  apply List.mem_zipIdx_iff_getElem?.mpr
  simp only [List.getElem?_eq_getElem inside, entry]

theorem nativeIntegerIteratorKeyRead_persistent_owner (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table : Nat)
    (objectValue : Nat → Int) (entries : List (PythonSetProbeEntry Int))
    (represented : NativeSetTableWords heap dummy objectValue table entries) (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length))
    (position held : Nat) (read : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * position) held)
    (positive : 0 < held) (different : held ≠ dummy) :
    (nativeSetKeyAddress table position, held) ∈ nativeSetReferenceSlots table entries := by
  have inside : position < entries.length := by have bound := read.inside; change 2 * position < 2 * entries.length at bound; omega
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations heap dummy objectValue table entries represented owned position inside
  have same : pointer = held := Option.some.inj (keyRead.observed.symm.trans read.observed)
  subst pointer
  have nonzero : held ≠ 0 := by omega
  simp only [nativeSetEntryDecode, ite_eq_right nonzero, ite_eq_right different] at decoded
  split at decoded
  · cases decoded
  · exact nativeSetReferenceSlots_active_member table entries position inside _ held _ (Option.some.inj decoded).symm

theorem nativeIntegerSetKeySuffix_value_transport (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (oldValue newValue : Nat → Int) (table position : Nat) (entries remaining : List (PythonSetProbeEntry Int)) (pool : Nat → Prop)
    (represented : NativeSetTableWords heap dummy oldValue table entries) (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length))
    (active : ∀ slot, slot < entries.length → ∀ value pointer cached, sourceSetProbeArray entries slot = .active value pointer cached → pool pointer)
    (suffix : NativeSetKeySuffix heap dummy oldValue table position remaining) (bounded : position + remaining.length ≤ entries.length)
    (values : ∀ pointer, pool pointer → newValue pointer = oldValue pointer) :
    NativeSetKeySuffix heap dummy newValue table position remaining := by
  intro index inside
  have words := suffix index inside
  cases entry : sourceSetProbeArray remaining index with
  | empty | dummy => simpa only [entry, NativeSetEntryValid] using words
  | active value pointer cached =>
    rw [entry] at words
    have read : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * (position + index)) pointer :=
      ⟨owned, by change 2 * (position + index) < 2 * entries.length; omega, by
        simpa only [nativeWordAddress, nativeSetTableBuffer, nativeSetKeyAddress, nativeSetEntryWords, ← Nat.mul_assoc] using words.1⟩
    have registered := nativeIntegerIteratorKeyRead_registered allocations heap dummy table oldValue entries pool represented owned active
      (position + index) pointer read words.2.1 words.2.2.2.1
    exact ⟨words.1, words.2.1, words.2.2.1, words.2.2.2.1, (values pointer registered).trans words.2.2.2.2.1, words.2.2.2.2.2⟩

theorem nativeIntegerSetIteratorCursor_value_transport (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (oldValue newValue : Nat → Int) (iterator object table : Nat) (state : SourceSetStoredState Int)
    (fields : NativeSetIteratorFields) (remaining : List (PythonSetProbeEntry Int)) (pool : Nat → Prop)
    (represented : NativeSetTableWords heap dummy oldValue table state.array.entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (cursor : NativeSetIteratorCursor heap dummy oldValue iterator object table state fields remaining)
    (values : ∀ pointer, pool pointer → newValue pointer = oldValue pointer) :
    NativeSetIteratorCursor heap dummy newValue iterator object table state fields remaining :=
  ⟨cursor.words, cursor.setPointer, cursor.used, cursor.ending,
    nativeIntegerSetKeySuffix_value_transport allocations heap dummy oldValue newValue table fields.position state.array.entries remaining pool represented owned active
      cursor.tableWords (by have ending := cursor.ending; omega) values, cursor.lengthHint⟩

end LNF.Reducible
