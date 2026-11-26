module

public import LNF.Reducible.SourceNativeSetCallGeometry

public section

/-! Shared native registry updates retain every other receiver record.
Post-update separation is derived from actual original/embedded/fresh table
geometry and initially owned peer views, not supplied as an output frame. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeSetRegistry (V : Type u) where
  allocations : List NativeWordBuffer
  heap : NativeWordHeap
  records : Nat → Option (Nat × SourceSetStoredState V)

@[expose] def nativeSetRegistryReceiver (registry : NativeSetRegistry V) (table : Nat) (state : SourceSetStoredState V) : NativeSetReceiverState V :=
  ⟨registry.allocations, registry.heap, table, state⟩

@[expose] def nativeSetRegistryWrite (registry : NativeSetRegistry V) (object : Nat) (result : NativeSetResizeDriverResult V) : NativeSetRegistry V :=
  ⟨result.allocations, result.heap, fun other => if other = object then some (result.destination, result.state) else registry.records other⟩

@[expose] def NativeSetRegistrySeparated (scratch : Nat) (registry : NativeSetRegistry V) : Prop :=
  ∀ object table state otherObject otherTable otherState, registry.records object = some (table, state) →
    registry.records otherObject = some (otherTable, otherState) → object ≠ otherObject →
    NativeSetOtherReceiverSeparated object table state.array.entries.length scratch otherObject otherTable otherState.array.entries.length

structure NativeSetRegistryReady (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V) : Prop where
  fields : ∀ object table state, registry.records object = some (table, state) →
    NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver registry table state)
  separated : NativeSetRegistrySeparated scratch registry

omit [DecidableEq V] in
theorem nativeSetRegistryWrite_self (registry : NativeSetRegistry V) (object : Nat) (result : NativeSetResizeDriverResult V) :
    (nativeSetRegistryWrite registry object result).records object = some (result.destination, result.state) := by simp [nativeSetRegistryWrite]

omit [DecidableEq V] in
theorem nativeSetRegistryWrite_other (registry : NativeSetRegistry V) (object other : Nat) (result : NativeSetResizeDriverResult V) (different : other ≠ object) :
    (nativeSetRegistryWrite registry object result).records other = registry.records other := by simp [nativeSetRegistryWrite, different]

omit [DecidableEq V] in
theorem nativeSetCurrentTableGeometry_disjoint (allocations : List NativeWordBuffer) (object original oldSlots : Nat) (result : NativeSetResizeDriverResult V)
    (geometry : NativeSetCurrentTableGeometry allocations object original oldSlots result) (view : NativeWordBuffer) (owned : NativeWordOwns allocations view)
    (objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) view) (oldSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer original oldSlots) view) :
    NativeWordBuffersDisjoint (nativeSetTableBuffer result.destination result.state.array.entries.length) view := by
  rcases geometry with originalRange | smallRange | fresh
  · rw [originalRange.1, originalRange.2]; exact oldSeparate
  · rw [smallRange.1, smallRange.2]
    exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) objectSeparate
  · exact fresh view owned

omit [DecidableEq V] in
theorem nativeSetCurrentTableGeometry_peer_separated (allocations : List NativeWordBuffer) (object original oldSlots scratch : Nat) (result : NativeSetResizeDriverResult V)
    (geometry : NativeSetCurrentTableGeometry allocations object original oldSlots result) (otherObject otherTable otherSlots : Nat)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer otherObject)) (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer otherTable otherSlots))
    (before : NativeSetOtherReceiverSeparated object original oldSlots scratch otherObject otherTable otherSlots) :
    NativeSetOtherReceiverSeparated object result.destination result.state.array.entries.length scratch otherObject otherTable otherSlots :=
  ⟨⟨before.1.1, nativeSetCurrentTableGeometry_disjoint allocations object original oldSlots result geometry _ objectOwned before.1.1 before.1.2.1, before.1.2.2⟩,
    ⟨before.2.1, nativeSetCurrentTableGeometry_disjoint allocations object original oldSlots result geometry _ tableOwned before.2.1 before.2.2.1, before.2.2.2⟩⟩

theorem nativeSetOtherReceiverSeparated_reverse (object table slots scratch otherObject otherTable otherSlots : Nat)
    (before : NativeSetOtherReceiverSeparated object table slots scratch otherObject otherTable otherSlots)
    (scratchObject : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8))
    (scratchTable : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetTableBuffer scratch 8)) :
    NativeSetOtherReceiverSeparated otherObject otherTable otherSlots scratch object table slots :=
  ⟨⟨before.1.1.symm, before.2.1.symm, scratchObject.symm⟩, ⟨before.1.2.1.symm, before.2.2.1.symm, scratchTable.symm⟩⟩

omit [DecidableEq V] in
theorem nativeSetRegistryWrite_separated (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (object table : Nat) (state : SourceSetStoredState V)
    (present : registry.records object = some (table, state)) (result : NativeSetResizeDriverResult V)
    (geometry : NativeSetCurrentTableGeometry registry.allocations object table state.array.entries.length result)
    (current : NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch) :
    NativeSetRegistrySeparated scratch (nativeSetRegistryWrite registry object result) := by
  intro left leftTable leftState right rightTable rightState leftPresent rightPresent different
  by_cases leftCurrent : left = object
  · subst left
    have selected : (result.destination, result.state) = (leftTable, leftState) := Option.some.inj ((nativeSetRegistryWrite_self registry object result).symm.trans leftPresent)
    cases selected
    have rightOther : right ≠ object := Ne.symm different
    rw [nativeSetRegistryWrite_other registry object right result rightOther] at rightPresent
    have peer := ready.fields right rightTable rightState rightPresent
    exact nativeSetCurrentTableGeometry_peer_separated registry.allocations object table _ scratch result geometry right rightTable _ peer.storage.1 peer.storage.2.1
      (ready.separated object table state right rightTable rightState present rightPresent different)
  · rw [nativeSetRegistryWrite_other registry object left result leftCurrent] at leftPresent
    by_cases rightCurrent : right = object
    · subst right
      have selected : (result.destination, result.state) = (rightTable, rightState) := Option.some.inj ((nativeSetRegistryWrite_self registry object result).symm.trans rightPresent)
      cases selected
      have peer := ready.fields left leftTable leftState leftPresent
      have forward := nativeSetCurrentTableGeometry_peer_separated registry.allocations object table _ scratch result geometry left leftTable _ peer.storage.1 peer.storage.2.1
        (ready.separated object table state left leftTable leftState present leftPresent (Ne.symm different))
      exact nativeSetOtherReceiverSeparated_reverse object result.destination result.state.array.entries.length scratch left leftTable leftState.array.entries.length forward current.2.2.1 current.2.2.2
    · rw [nativeSetRegistryWrite_other registry object right result rightCurrent] at rightPresent
      exact ready.separated left leftTable leftState right rightTable rightState leftPresent rightPresent different

end LNF.Reducible
