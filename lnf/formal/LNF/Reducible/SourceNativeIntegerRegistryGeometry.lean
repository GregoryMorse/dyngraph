module

public import LNF.Reducible.SourceNativeIntegerPeerReceiver

public section

/-! Common initial payload/type/shared views for every actual receiver.
Uniform shared enclosing witnesses survive the same selected add and computed
destination. This supplies geometry for selecting a different receiver later. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerReceiverParameters (p : NativeIntegerProbeParameters) (object table bits : Nat) : NativeIntegerProbeParameters :=
  {p with object := object, table := table, tableBits := bits}

@[expose] def NativeIntegerReceiverPayloadGeometry (p : NativeIntegerProbeParameters) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  ∀ object table state, records object = some (table, state) → ∀ pointer, pool pointer →
    NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer))

@[expose] def NativeIntegerReceiverTypeGeometry (p : NativeIntegerProbeParameters) (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  ∀ object table state, records object = some (table, state) →
    NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeLongHashTypeBuffer p.intType) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) (nativeLongHashTypeBuffer p.intType)

@[expose] def NativeIntegerReceiverSharedGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters) (scratch : Nat)
    (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  ∀ buffer, buffer ∈ nativeIntegerSharedFieldBuffers p → ∃ kept,
    NativeWordOwns allocations kept ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept ∧
    kept.base ≤ buffer.base ∧ buffer.base + buffer.bytes ≤ kept.base + 8 * kept.words ∧
    (∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨kept.base, 8 * kept.words⟩) ∧
    ∀ object table state, records object = some (table, state) →
      NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept ∧ NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) kept

@[expose] def nativeIntegerReceiverRecordsWrite (records : Nat → Option (Nat × SourceSetStoredState Int)) (object : Nat)
    (result : NativeSetResizeDriverResult Int) : Nat → Option (Nat × SourceSetStoredState Int) :=
  fun other => if other = object then some (result.destination, result.state) else records other

theorem nativeIntegerReceiverSharedGeometry_project (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters) (scratch : Nat)
    (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (geometry : NativeIntegerReceiverSharedGeometry allocations p scratch pool records)
    (object table : Nat) (state : SourceSetStoredState Int) (present : records object = some (table, state)) :
    NativeIntegerRegistrySharedGeometry allocations (nativeIntegerReceiverParameters p object table state.array.tableBits) state.array.entries scratch pool := by
  intro buffer member
  obtain ⟨kept, owned, scratchSeparate, lower, upper, counters, receivers⟩ := geometry buffer member
  exact ⟨kept, owned, (receivers object table state present).1, (receivers object table state present).2, scratchSeparate, lower, upper, counters⟩

theorem nativeIntegerReceiverGeometry_updated (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (present : records p.object = some (p.table, state))
    (payloads : NativeIntegerReceiverPayloadGeometry p pool records) (types : NativeIntegerReceiverTypeGeometry p records)
    (shared : NativeIntegerReceiverSharedGeometry allocations p scratch pool records) (selected : pool p.queryPointer)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (current : NativeIntegerRegistryBank result.allocations after
      (nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result) result.state.array.entries scratch longHashSymbol pool)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch)
    (destination : NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result) :
    let next := nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result
    let written := nativeIntegerReceiverRecordsWrite records p.object result
    NativeIntegerReceiverPayloadGeometry next pool written ∧ NativeIntegerReceiverTypeGeometry next written ∧
      NativeIntegerReceiverSharedGeometry result.allocations next scratch pool written := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro object table peerState peerPresent pointer member
    by_cases same : object = p.object
    · subst object
      simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte] at peerPresent
      have pair := Option.some.inj peerPresent; cases pair
      exact ⟨(current.payloads pointer member).2.1, (current.payloads pointer member).2.2.1⟩
    · simp only [nativeIntegerReceiverRecordsWrite, ite_eq_right same] at peerPresent
      exact payloads object table peerState peerPresent pointer member
  · intro object table peerState peerPresent
    by_cases same : object = p.object
    · subst object
      simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte] at peerPresent
      have pair := Option.some.inj peerPresent; cases pair
      exact ⟨current.typeGeometry.objectSeparate, current.typeGeometry.tableSeparate⟩
    · simp only [nativeIntegerReceiverRecordsWrite, ite_eq_right same] at peerPresent
      exact types object table peerState peerPresent
  · intro buffer member
    have beforeMember : buffer ∈ nativeIntegerSharedFieldBuffers p := member
    obtain ⟨kept, owned, scratchSeparate, lower, upper, counters, receivers⟩ := shared buffer beforeMember
    have selectedRanges := receivers p.object p.table state present
    have positive := nativeIntegerSharedFieldBuffers_positive p buffer beforeMember
    have retained := frame kept owned (by omega) (counters p.queryPointer selected) selectedRanges.1 selectedRanges.2 scratchSeparate
    refine ⟨kept, retained.1, scratchSeparate, lower, upper, counters, ?_⟩
    intro object table peerState peerPresent
    by_cases same : object = p.object
    · subst object
      simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte] at peerPresent
      have pair := Option.some.inj peerPresent; cases pair
      exact ⟨selectedRanges.1, nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result destination
        kept owned selectedRanges.1 selectedRanges.2⟩
    · simp only [nativeIntegerReceiverRecordsWrite, ite_eq_right same] at peerPresent
      exact receivers object table peerState peerPresent

end LNF.Reducible
