module

public import LNF.Reducible.SourceNativeSetRegistry

public section

/-! ONE actual native client receiver call updates the shared registry.
All peer fields and post-update separation are derived on the same heap;
normal results derive global continuation readiness. Error keeps its actual
write and framed peers without assuming a successful whole registry output. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetRegistryCall (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (object : Nat) (request : NativeSetReceiverRequest V) (registry : NativeSetRegistry V)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult V) (cost : SourceSetCallCost) : Prop :=
  ∃ table state, registry.records object = some (table, state) ∧
    NativeSetReceiverCall dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table state) outcome result cost ∧
    NativeSetCurrentTableGeometry registry.allocations object table state.array.entries.length result ∧
    (∀ kept, NativeWordOwns registry.allocations kept → 0 < kept.words → NativeSetClientProtected object table state.array.entries.length scratch kept →
      NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = registry.heap address)

omit [DecidableEq V] in
theorem nativeSetRegistryWrite_domain (registry : NativeSetRegistry V) (object table : Nat) (state : SourceSetStoredState V)
    (present : registry.records object = some (table, state)) (result : NativeSetResizeDriverResult V) (other : Nat) :
    ((nativeSetRegistryWrite registry object result).records other).isSome = (registry.records other).isSome := by
  by_cases selected : other = object
  · subst other; rw [nativeSetRegistryWrite_self, present]; rfl
  · rw [nativeSetRegistryWrite_other registry object other result selected]

theorem nativeSetRegistryCall_preserves (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (object : Nat) (request : NativeSetReceiverRequest V) (registry : NativeSetRegistry V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (run : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) :
    NativeSetRegistrySeparated scratch (nativeSetRegistryWrite registry object result) ∧
      (∀ branch, outcome = some branch → NativeSetRegistryReady dummy objectValue scratch (nativeSetRegistryWrite registry object result)) ∧
      ∀ otherObject otherTable otherState, otherObject ≠ object → registry.records otherObject = some (otherTable, otherState) →
        NativeSetReceiverReady dummy objectValue otherObject scratch (nativeSetRegistryReceiver (nativeSetRegistryWrite registry object result) otherTable otherState) := by
  obtain ⟨table, state, present, call, geometry, frames⟩ := run
  have current := ready.fields object table state present
  obtain ⟨choice, answer, source, native, path, post, ranges, costs⟩ := call
  have call : NativeSetReceiverCall dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table state) outcome result cost :=
    ⟨choice, answer, source, native, path, post, ranges, costs⟩
  have peers : ∀ otherObject otherTable otherState, otherObject ≠ object → registry.records otherObject = some (otherTable, otherState) →
      NativeSetReceiverReady dummy objectValue otherObject scratch (nativeSetRegistryReceiver (nativeSetRegistryWrite registry object result) otherTable otherState) := by
    intro otherObject otherTable otherState different otherPresent
    exact nativeSetStoredCallClient_other_ready registry.allocations registry.heap dummy objectValue object table scratch state request.query request.identity (hash request.query)
      (request.malloc (nativeSetRegistryReceiver registry table state)) path post ranges
      frames
      otherObject otherTable otherState (ready.fields otherObject otherTable otherState otherPresent)
      (ready.separated object table state otherObject otherTable otherState present otherPresent (Ne.symm different))
  have separated := nativeSetRegistryWrite_separated dummy objectValue scratch registry ready object table state present result geometry ranges
  refine ⟨separated, ?_, peers⟩
  intro branch normal
  have successful : NativeSetReceiverCall dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table state) (some branch) result cost := by rw [← normal]; exact call
  have after := nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table state) successful current
  refine ⟨?_, separated⟩
  intro otherObject otherTable otherState otherPresent
  by_cases selected : otherObject = object
  · subst otherObject
    have same : (result.destination, result.state) = (otherTable, otherState) := Option.some.inj ((nativeSetRegistryWrite_self registry object result).symm.trans otherPresent)
    cases same
    exact after
  · rw [nativeSetRegistryWrite_other registry object otherObject result selected] at otherPresent
    exact peers otherObject otherTable otherState selected otherPresent


theorem nativeSetRegistryCall_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (request : NativeSetReceiverRequest V) (valid : NativeSetReceiverRequestValid dummy objectValue hash request) :
    ∃ outcome result cost,
      NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost ∧
      NativeSetRegistrySeparated scratch (nativeSetRegistryWrite registry object result) ∧
      (∀ branch, outcome = some branch → NativeSetRegistryReady dummy objectValue scratch (nativeSetRegistryWrite registry object result)) ∧
      ∀ otherObject otherTable otherState, otherObject ≠ object → registry.records otherObject = some (otherTable, otherState) →
        NativeSetReceiverReady dummy objectValue otherObject scratch (nativeSetRegistryReceiver (nativeSetRegistryWrite registry object result) otherTable otherState) := by
  have current := ready.fields object table state present
  obtain ⟨outcome, choice, result, cost, answer, source, native, path, post, ranges, geometry, frames, rounds, slots, comparisons, costs⟩ :=
    nativeSetStoredCallClient_geometry_exists registry.allocations current.allocationsValid registry.heap current.heapValid dummy dummyPositive dummyBound objectValue
      object table scratch hash (request.malloc (nativeSetRegistryReceiver registry table state))
      (valid.allocator (nativeSetRegistryReceiver registry table state) current.allocationsValid) state current.represented current.storage
      current.allocation current.countMatch current.metadata current.ranges request.query request.identity valid.entry request.adding
  have call : NativeSetReceiverCall dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table state) outcome result cost :=
    ⟨choice, answer, source, native, path, post, ranges, costs⟩
  have run : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost :=
    ⟨table, state, present, call, geometry, fun kept owned positive initialRegions => frames kept owned positive initialRegions.1 initialRegions.2.1 initialRegions.2.2⟩
  exact ⟨outcome, result, cost, run, nativeSetRegistryCall_preserves dummy objectValue scratch hash object request registry run ready⟩

end LNF.Reducible
