module

public import LNF.NativeLongValueDecode

public section

/-! Byte ranges preserved by the actual ordered library payload. The input
describes write destinations, rather than assuming a desired final heap.
Integer size/digit observations are transported on the same live owner list. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeByteLibraryRangeSafe (event : NativeByteLibraryMemoryEvent) (kept : NativeByteBuffer) : Prop :=
  match event with
  | .scalar (.read _ _ _) => True
  | .scalar (.store address width _) => NativeByteBuffersDisjoint ⟨address, width⟩ kept
  | .memset buffer => NativeByteBuffersDisjoint ⟨buffer.base, 8 * buffer.words⟩ kept
  | .memcpy _ destination => NativeByteBuffersDisjoint ⟨destination.base, 8 * destination.words⟩ kept

theorem nativeByteBuffersDisjoint_subrange (whole kept : NativeByteBuffer) (address width : Nat)
    (separate : NativeByteBuffersDisjoint whole kept) (lower : whole.base ≤ address)
    (upper : address + width ≤ whole.base + whole.bytes) :
    NativeByteBuffersDisjoint ⟨address, width⟩ kept := by
  unfold NativeByteBuffersDisjoint at *
  dsimp only at *
  omega

theorem nativeOwnedByteLibraryStep_range_frame (allocations : List NativeWordBuffer)
    {event : NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (step : NativeOwnedByteLibraryStep allocations event heap after) (kept : NativeByteBuffer)
    (safe : NativeByteLibraryRangeSafe event kept) (address : Nat)
    (lower : kept.base ≤ address) (upper : address < kept.base + kept.bytes) : after address = heap address := by
  cases step with
  | scalar actual =>
    cases actual with
    | read => rfl
    | store heap destination width value owned =>
      exact nativeByteStoreLE_outside heap destination width value address (by
        change destination + width ≤ kept.base ∨ kept.base + kept.bytes ≤ destination at safe
        omega)
  | memset heap buffer owned =>
    have outside : ¬ NativeByteAllocationMember buffer address := by
      change buffer.base + 8 * buffer.words ≤ kept.base ∨ kept.base + kept.bytes ≤ buffer.base at safe
      unfold NativeByteAllocationMember
      omega
    simp only [nativeByteMemsetHeap, outside, ite_false]
  | memcpy heap source destination sourceOwned destinationOwned size separate =>
    have outside : ¬ NativeByteAllocationMember destination address := by
      change destination.base + 8 * destination.words ≤ kept.base ∨ kept.base + kept.bytes ≤ destination.base at safe
      unfold NativeByteAllocationMember
      omega
    simp only [nativeByteMemcpyHeap, outside, ite_false]

theorem nativeOwnedByteLibraryRun_range_frame (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteLibraryRun allocations events heap after) (kept : NativeByteBuffer)
    (safe : ∀ event, event ∈ events → NativeByteLibraryRangeSafe event kept) :
    ∀ address, kept.base ≤ address → address < kept.base + kept.bytes → after address = heap address := by
  induction run with
  | done => intro address lower upper; rfl
  | next step rest ih =>
    intro address lower upper
    exact (ih (by intro event member; exact safe event (List.mem_cons_of_mem _ member)) address lower upper).trans
      (nativeOwnedByteLibraryStep_range_frame allocations step kept (safe _ (by simp)) address lower upper)

theorem nativeLongFields_library_range_frame (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteLibraryRun allocations events heap after) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields allocations heap object size digits)
    (safe : ∀ event, event ∈ events → NativeByteLibraryRangeSafe event ⟨object + 16, 8 + 4 * size.natAbs⟩) :
    NativeLongFields allocations after object size digits := by
  have frame := nativeOwnedByteLibraryRun_range_frame allocations run ⟨object + 16, 8 + 4 * size.natAbs⟩ safe
  dsimp only at frame
  exact { fields with
    sizeRead := nativeOwnedByteRead_frame allocations heap after _ _ _ fields.sizeRead (by
      intro address lower upper
      exact frame address lower (by omega))
    digitRead := by
      intro index inside
      exact nativeOwnedByteRead_frame allocations heap after _ _ _ (fields.digitRead index inside) (by
        intro address lower upper
        unfold nativeLongDigitAddress at lower upper
        exact frame address (by omega) (by omega)) }

theorem nativeLongDecodedValue_library_range_frame (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteLibraryRun allocations events heap after) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields allocations heap object size digits)
    (safe : ∀ event, event ∈ events → NativeByteLibraryRangeSafe event ⟨object + 16, 8 + 4 * size.natAbs⟩) :
    nativeLongObjectValue after object = nativeLongObjectValue heap object ∧
      nativeLongDecodedValue after object = nativeLongDecodedValue heap object := by
  have current := nativeLongFields_library_range_frame allocations run object size digits fields safe
  exact ⟨(nativeLongObjectValue_fields allocations after object size digits current).trans
      (nativeLongObjectValue_fields allocations heap object size digits fields).symm,
    (nativeLongDecodedValue_fields allocations after object size digits current).trans
      (nativeLongDecodedValue_fields allocations heap object size digits fields).symm⟩

end LNF
