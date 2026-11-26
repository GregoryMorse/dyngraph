module

public import LNF.NativeByteLifetime
public import LNF.NativeGCAllocationControl
public import LNF.Reducible.SourceNativeGCIteratorOwner

public section

/-! SAME eight-word GC whole allocation and two zero-prefix word stores now
have actual byte realization. Original word prefix trace and byte/control
fields agree by derived projection. Allocation NULL is a handoff before error
construction; generation control/collector/header remain following phases. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeGCBytePrefixHeap (heap : NativeByteHeap) (gcBase : Nat) : NativeByteHeap :=
  nativeByteStoreLE (nativeByteStoreLE (nativeByteInvalidateHeap heap (nativeGCAllocationBuffer gcBase 6)) gcBase 8 0) (gcBase + 8) 8 0

theorem nativeGCBytePrefixHeap_projection (heap : NativeByteHeap) (gcBase : Nat) (aligned : gcBase % 8 = 0) :
    nativeAlignedByteWordHeap (nativeGCBytePrefixHeap heap gcBase) =
      nativeGCPrefixInit (nativeWordAllocateHeap (nativeAlignedByteWordHeap heap) (nativeGCAllocationBuffer gcBase 6)) gcBase := by
  have nextAligned : (gcBase + 8) % 8 = 0 := by omega
  unfold nativeGCBytePrefixHeap nativeGCPrefixInit
  rw [nativeAlignedByteWordHeap_store _ (gcBase + 8) 0 nextAligned, nativeAlignedByteWordHeap_store _ gcBase 0 aligned,
    nativeByteInvalidateHeap_projection _ _ aligned]
  rfl

theorem nativeGCBytePrefixHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (gcBase : Nat) :
    NativeByteHeapValid (nativeGCBytePrefixHeap heap gcBase) :=
  nativeByteStoreLE_valid _ (nativeByteStoreLE_valid _ (nativeByteInvalidateHeap_valid heap valid _) gcBase 8 0) (gcBase + 8) 8 0

omit [DecidableEq V] in
theorem nativeGCBytePrefixHeap_memory (registry : NativeSetRegistry V) (heap : NativeByteHeap) (gcBase : Nat)
    (fresh : NativeGCIteratorFresh registry.allocations gcBase) :
    NativeByteAllocateStep registry.allocations heap (nativeGCAllocationBuffer gcBase 6)
      (nativeGCIteratorPrefixRegistry registry gcBase).allocations (nativeByteInvalidateHeap heap (nativeGCAllocationBuffer gcBase 6)) ∧
    NativeOwnedByteRun (nativeGCIteratorPrefixRegistry registry gcBase).allocations
      [.store gcBase 8 0, .store (gcBase + 8) 8 0]
      (nativeByteInvalidateHeap heap (nativeGCAllocationBuffer gcBase 6)) (nativeGCBytePrefixHeap heap gcBase) := by
  have firstOwned : NativeByteOwns (nativeGCIteratorPrefixRegistry registry gcBase).allocations ⟨gcBase, 8⟩ :=
    ⟨nativeGCAllocationBuffer gcBase 6, List.mem_cons_self, Nat.le_refl _, by change gcBase + 8 ≤ gcBase + 8 * (2 + 6); omega⟩
  have secondOwned : NativeByteOwns (nativeGCIteratorPrefixRegistry registry gcBase).allocations ⟨gcBase + 8, 8⟩ :=
    ⟨nativeGCAllocationBuffer gcBase 6, List.mem_cons_self, by change gcBase ≤ gcBase + 8; omega,
      by change gcBase + 8 + 8 ≤ gcBase + 8 * (2 + 6); omega⟩
  exact ⟨.allocate registry.allocations heap _ fresh.1 fresh.2,
    .next (.store _ gcBase 8 0 firstOwned) (.next (.store _ (gcBase + 8) 8 0 secondOwned) (.done _))⟩

omit [DecidableEq V] in
theorem nativeGCBytePrefixHeap_old_read (registry : NativeSetRegistry V) (heap : NativeByteHeap) (gcBase : Nat)
    (fresh : NativeGCIteratorFresh registry.allocations gcBase) (address width value : Nat)
    (read : NativeOwnedByteRead registry.allocations heap address width value) :
    NativeOwnedByteRead (nativeGCIteratorPrefixRegistry registry gcBase).allocations (nativeGCBytePrefixHeap heap gcBase) address width value := by
  have fullSeparate := nativeByteOwns_fresh_disjoint registry.allocations (nativeGCAllocationBuffer gcBase 6) fresh.2 _ read.owned
  change gcBase + 8 * (2 + 6) ≤ address ∨ address + width ≤ gcBase at fullSeparate
  have firstSeparate : NativeByteBuffersDisjoint ⟨gcBase, 8⟩ ⟨address, width⟩ := by
    change gcBase + 8 ≤ address ∨ address + width ≤ gcBase; omega
  have secondSeparate : NativeByteBuffersDisjoint ⟨gcBase + 8, 8⟩ ⟨address, width⟩ := by
    change gcBase + 8 + 8 ≤ address ∨ address + width ≤ gcBase + 8; omega
  have allocated := nativeByteInvalidateHeap_owned_read registry.allocations heap _ fresh.2 address width value read
  have first := nativeOwnedByteRead_storeLE_frame registry.allocations _ gcBase 8 0 address width value allocated firstSeparate
  have second := nativeOwnedByteRead_storeLE_frame registry.allocations _ (gcBase + 8) 8 0 address width value first secondSeparate
  exact ⟨nativeByteOwns_cons registry.allocations _ _ second.owned, second.observed⟩

omit [DecidableEq V] in
theorem nativeGCBytePrefixHeap_control_fields (registry : NativeSetRegistry V) (heap : NativeByteHeap) (gcBase : Nat)
    (fresh : NativeGCIteratorFresh registry.allocations gcBase) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    (fields : NativeGCControlFields registry.allocations heap addresses values) :
    NativeGCControlFields (nativeGCIteratorPrefixRegistry registry gcBase).allocations (nativeGCBytePrefixHeap heap gcBase) addresses values :=
  ⟨nativeGCBytePrefixHeap_old_read registry heap gcBase fresh _ _ _ fields.count,
    nativeGCBytePrefixHeap_old_read registry heap gcBase fresh _ _ _ fields.threshold,
    nativeGCBytePrefixHeap_old_read registry heap gcBase fresh _ _ _ fields.enabled,
    nativeGCBytePrefixHeap_old_read registry heap gcBase fresh _ _ _ fields.collecting,
    nativeGCBytePrefixHeap_old_read registry heap gcBase fresh _ _ _ fields.errorType⟩

inductive NativeGCIteratorBytePrefixRun (malloc : NativeSetRegistry V → Nat → Option Nat) :
    NativeSetRegistry V → NativeByteHeap → Option Nat → NativeSetRegistry V → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | error (registry : NativeSetRegistry V) (heap : NativeByteHeap) : registry.heap = nativeAlignedByteWordHeap heap → malloc registry 64 = none →
      NativeGCIteratorBytePrefixRun malloc registry heap none registry heap []
  | allocated (registry : NativeSetRegistry V) (heap : NativeByteHeap) (gcBase : Nat) :
      registry.heap = nativeAlignedByteWordHeap heap → malloc registry 64 = some gcBase → NativeGCIteratorFresh registry.allocations gcBase →
      NativeGCIteratorBytePrefixRun malloc registry heap (some (nativeGCObjectAddress gcBase)) (nativeGCIteratorPrefixRegistry registry gcBase)
        (nativeGCBytePrefixHeap heap gcBase) [.store gcBase 8 0, .store (gcBase + 8) 8 0]

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrefixRun_exists (malloc : NativeSetRegistry V → Nat → Option Nat) (provenance : NativeGCIteratorMallocProvenance malloc)
    (registry : NativeSetRegistry V) (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap)
    (valid : NativeWordAllocationsValid registry.allocations) :
    ∃ answer after afterHeap events, NativeGCIteratorBytePrefixRun malloc registry heap answer after afterHeap events := by
  cases response : malloc registry 64 with
  | none => exact ⟨none, registry, heap, [], .error registry heap matching response⟩
  | some gcBase => exact ⟨_, _, _, _, .allocated registry heap gcBase matching response (provenance registry valid gcBase response)⟩

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrefixRun_project (malloc : NativeSetRegistry V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {answer : Option Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrefixRun malloc registry heap answer after afterHeap events) :
    (∃ wordEvents, NativeGCIteratorAllocationPrefixRun malloc registry answer after wordEvents) ∧
      after.heap = nativeAlignedByteWordHeap afterHeap ∧ events.length = (if answer.isSome then 2 else 0) := by
  cases run with
  | error matching response => exact ⟨⟨[], .error registry response⟩, matching, rfl⟩
  | allocated gcBase matching response fresh =>
    refine ⟨⟨_, .allocated registry gcBase response fresh⟩, ?_, rfl⟩
    change nativeGCPrefixInit (nativeWordAllocateHeap registry.heap (nativeGCAllocationBuffer gcBase 6)) gcBase = _
    rw [matching]
    exact (nativeGCBytePrefixHeap_projection heap gcBase fresh.1.2.1).symm

end LNF.Reducible
