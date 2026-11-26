module

public import LNF.Reducible.SourceNativeSetIteratorFields

public section

/-! Literal si_set/si_used/current used guards. Detached next reads only
si_set; size mismatch stores signed -1 before returning error. Exception
object allocation, refcount/type/GC and installed binary effects stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativeSetIteratorGuardOutcome where
  | detached
  | sizeChanged
  | proceed

@[expose] def nativeSetIteratorGuardEvents (iterator object saved current : Nat) : List NativeOwnedMemoryEvent :=
  [.read (nativeSetIteratorBuffer iterator) 2 object, .read (nativeSetIteratorBuffer iterator) 3 saved,
    .read (nativeSetHeaderBuffer object) 3 current]

inductive NativeSetIteratorGuardRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) : NativeSetIteratorGuardOutcome → NativeWordHeap → NativeSetIteratorFields → List NativeOwnedMemoryEvent → Prop where
  | detached : fields.setPointer = 0 → NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 2 0 →
      NativeSetIteratorGuardRun allocations heap iterator fields current .detached heap fields [.read (nativeSetIteratorBuffer iterator) 2 0]
  | changed : fields.setPointer ≠ 0 → fields.used ≠ current →
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 2 fields.setPointer →
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 3 fields.used →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer fields.setPointer) 3 current →
      NativeSetIteratorGuardRun allocations heap iterator fields current .sizeChanged (nativeWordStore heap (iterator + 24) (2 ^ 64 - 1))
        { fields with used := 2 ^ 64 - 1 }
        (nativeSetIteratorGuardEvents iterator fields.setPointer fields.used current ++ [.write (.store (nativeSetIteratorBuffer iterator) 3 (2 ^ 64 - 1))])
  | proceed : fields.setPointer ≠ 0 → fields.used = current →
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 2 fields.setPointer →
      NativeOwnedWordRead allocations heap (nativeSetIteratorBuffer iterator) 3 fields.used →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer fields.setPointer) 3 current →
      NativeSetIteratorGuardRun allocations heap iterator fields current .proceed heap fields (nativeSetIteratorGuardEvents iterator fields.setPointer fields.used current)

theorem nativeSetIteratorGuardRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (represented : NativeSetIteratorWords heap iterator fields)
    (currentRead : fields.setPointer ≠ 0 → NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer fields.setPointer) 3 current) :
    ∃ outcome after result events, NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events := by
  have reads := nativeSetIteratorWords_read allocations heap iterator fields owned represented
  by_cases detached : fields.setPointer = 0
  · exact ⟨.detached, heap, fields, _, .detached detached (by rw [← detached]; exact reads.1)⟩
  · by_cases same : fields.used = current
    · exact ⟨.proceed, heap, fields, _, .proceed detached same reads.1 reads.2.1 (currentRead detached)⟩
    · exact ⟨.sizeChanged, _, _, _, .changed detached same reads.1 reads.2.1 (currentRead detached)⟩

theorem nativeSetIteratorGuardRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) {outcome : NativeSetIteratorGuardOutcome} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events) : NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | detached zero read => exact .next (.read read) (.done _)
  | proceed attached same setRead usedRead currentRead => exact .next (.read setRead) (.next (.read usedRead) (.next (.read currentRead) (.done _)))
  | changed attached different setRead usedRead currentRead =>
    exact .next (.read setRead) (.next (.read usedRead) (.next (.read currentRead)
      (.next (.write (.store heap _ 3 _ usedRead.owned (by change 3 < 6; decide))) (.done _))))

theorem nativeSetIteratorGuardRun_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) {outcome : NativeSetIteratorGuardOutcome} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events)
    (represented : NativeSetIteratorWords heap iterator fields) : NativeSetIteratorWords after iterator result := by
  cases run with
  | detached | proceed => exact represented
  | changed => exact nativeSetIteratorWords_store_used heap iterator fields represented _ (by have positive := Nat.two_pow_pos 64; omega)

theorem nativeSetIteratorGuardRun_proceed (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current .proceed after result events) :
    fields.setPointer ≠ 0 ∧ fields.used = current ∧ after = heap ∧ result = fields := by
  cases run with | proceed attached same => exact ⟨attached, same, rfl, rfl⟩

theorem nativeSetIteratorGuardRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) {outcome : NativeSetIteratorGuardOutcome} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events) (kept : NativeWordBuffer)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) kept) (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run with
  | detached | proceed => rfl
  | changed => exact nativeWordStore_frame heap _ kept separate 3 (by change 3 < 6; decide) _ address member

theorem nativeSetIteratorSticky_not_current (current : Nat) (signedBound : current < 2 ^ 63) : (2 ^ 64 - 1 : Nat) ≠ current := by
  simp only [Nat.reducePow] at signedBound ⊢
  omega

theorem nativeSetIteratorSigned_compare (saved current : Nat) (savedBound : saved < 2 ^ 64) (currentBound : current < 2 ^ 64) :
    nativeSigned64Decode saved = nativeSigned64Decode current ↔ saved = current := by
  constructor
  · intro same
    have encoded := congrArg nativeSigned64Encode same
    simpa only [nativeSigned64Encode_decode saved savedBound, nativeSigned64Encode_decode current currentBound] using encoded
  · intro same; rw [same]

end LNF.Reducible
