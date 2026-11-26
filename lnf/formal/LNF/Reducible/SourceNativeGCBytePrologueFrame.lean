module

public import LNF.Reducible.SourceNativeGCBytePrologue

public section

/-! Arbitrary old owned word views survive the SAME allocation/count prefix
when their full byte footprints are separated from the count field. Fresh
whole-owner geometry derives iterator protection without a final certificate.
These frames stop before error construction or collector effects. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_owned_frame (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {answer : Option Nat} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap answer after afterHeap collect events)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view)
    (separate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨view.base, 8 * view.words⟩) :
    NativeWordOwns after.allocations view ∧ ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  cases run with
  | error registry initial => exact ⟨owned, fun _ _ => rfl⟩
  | allocated initial control =>
    have projected := nativeGCIteratorBytePrefixRun_project malloc initial
    cases initial with
    | allocated gcBase matching response fresh =>
      have old := nativeGCIteratorPrefixRegistry_frame registry gcBase fresh view owned
      exact ⟨old.1, fun address member =>
        (nativeGCAllocationControlRun_aligned_frame _ _ addresses values control view separate address member).trans
          ((congrFun projected.2.1.symm address).trans (old.2 address member))⟩

theorem nativeGCIteratorBytePrologueRun_whole_protected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    {after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap collect events) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
      NativeGCIteratorProtected scratch after gcBase := by
  cases run with
  | allocated initial control =>
    cases initial with
    | allocated gcBase matching response fresh =>
      exact ⟨gcBase, rfl, List.mem_cons_self,
        nativeGCIteratorPrefixRegistry_whole_protected dummy objectValue scratch hash registry graph ready gcBase fresh⟩

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_fresh_allocation (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap collect events) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeGCIteratorFresh registry.allocations gcBase ∧
      after.allocations = nativeGCAllocationBuffer gcBase 6 :: registry.allocations := by
  cases run with
  | allocated initial control =>
    cases initial with
    | allocated gcBase matching response fresh => exact ⟨gcBase, rfl, fresh, rfl⟩

end LNF.Reducible
