module

public import LNF.Reducible.SourceNativeIntegerTransientGraphRelease
import LNF.NativeByteWordFrames
import LNF.NativeSetValueFrames

public section

/-! The actual integer counter store retains separated receiver words and
owners. Stable registered values transport their entry decoder; ordinary
receiver readiness then derives the current normal continuation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerCounter_store_word_frame (heap : NativeByteHeap) (held value : Nat)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) kept) :
    ∀ address, NativeWordMember kept address →
      nativeAlignedByteWordHeap (nativeByteStoreLE heap held 8 value) address = nativeAlignedByteWordHeap heap address := by
  apply nativeAlignedByteWordHeap_byte_frame
  intro byte member
  change held + 8 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ held at separate
  change kept.base ≤ byte ∧ byte < kept.base + 8 * kept.words at member
  exact nativeByteStoreLE_outside heap held 8 value byte (by omega)

theorem nativeIntegerCounter_store_receiver_fields
    (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (held value dummy object table : Nat)
    (state : SourceSetStoredState Int) (pool : Nat → Prop)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) dummy (nativeLongDecodedValue heap) object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length)
    (objectSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetObjectBuffer object))
    (tableSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ entryValue pointer cached,
      sourceSetProbeArray state.array.entries slot = .active entryValue pointer cached → pool pointer)
    (values : ∀ pointer, pool pointer → nativeLongDecodedValue (nativeByteStoreLE heap held 8 value) pointer = nativeLongDecodedValue heap pointer) :
    NativeSetStoredWords (nativeAlignedByteWordHeap (nativeByteStoreLE heap held 8 value)) dummy
      (nativeLongDecodedValue (nativeByteStoreLE heap held 8 value)) object table state ∧
      NativeSetStorage allocations object table state.array.entries.length := by
  have words := nativeSetStoredWords_client_frame (nativeAlignedByteWordHeap heap)
    (nativeAlignedByteWordHeap (nativeByteStoreLE heap held 8 value)) dummy (nativeLongDecodedValue heap) object table state represented
    (nativeIntegerCounter_store_word_frame heap held value _ objectSeparate)
    (nativeIntegerCounter_store_word_frame heap held value _ tableSeparate)
  have currentTable := nativeSetTableWords_value_transport _ dummy (nativeLongDecodedValue heap)
    (nativeLongDecodedValue (nativeByteStoreLE heap held 8 value)) table state.array.entries words.2.2.2.2.1
    (fun slot inside entryValue pointer cached atSlot => values pointer (active slot inside entryValue pointer cached atSlot))
  exact ⟨⟨words.1, words.2.1, words.2.2.1, words.2.2.2.1, currentTable, words.2.2.2.2.2⟩, storage⟩

theorem nativeIntegerCounter_store_receiver_ready
    (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (held value dummy object table scratch : Nat)
    (state : SourceSetStoredState Int) (pool : Nat → Prop)
    (before : NativeSetReceiverReady dummy (nativeLongDecodedValue heap) object scratch
      ⟨allocations, nativeAlignedByteWordHeap heap, table, state⟩)
    (valid : NativeByteHeapValid (nativeByteStoreLE heap held 8 value))
    (objectSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetObjectBuffer object))
    (tableSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ entryValue pointer cached,
      sourceSetProbeArray state.array.entries slot = .active entryValue pointer cached → pool pointer)
    (values : ∀ pointer, pool pointer → nativeLongDecodedValue (nativeByteStoreLE heap held 8 value) pointer = nativeLongDecodedValue heap pointer) :
    NativeSetReceiverReady dummy (nativeLongDecodedValue (nativeByteStoreLE heap held 8 value)) object scratch
      ⟨allocations, nativeAlignedByteWordHeap (nativeByteStoreLE heap held 8 value), table, state⟩ := by
  have fields := nativeIntegerCounter_store_receiver_fields allocations heap held value dummy object table state pool before.represented before.storage
    objectSeparate tableSeparate active values
  exact ⟨before.allocationsValid, nativeAlignedByteWordHeap_valid _ valid, fields.1, fields.2,
    before.countMatch, before.allocation, before.metadata, before.ranges⟩

end LNF.Reducible
