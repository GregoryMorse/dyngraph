module

public import LNF.Reducible.SourceNativeSetIteratorRetire

public section

/-! Literal si_set observation precedes primitive iterator client lease
release. Native untrack/XDECREF/GC_Del implementations are separate effects;
this relation states only the owned payload-read/lifetime projection. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive NativeSetIteratorClientRelease (registry : NativeSetRegistry V) (iterator : Nat) (fields : NativeSetIteratorFields) :
    NativeSetRegistry V → List NativeOwnedMemoryEvent → Prop where
  | release : NativeOwnedWordRead registry.allocations registry.heap (nativeSetIteratorBuffer iterator) 2 fields.setPointer →
      nativeSetIteratorBuffer iterator ∈ registry.allocations →
      NativeSetIteratorClientRelease registry iterator fields (nativeSetIteratorRetireRegistry registry iterator)
        [.read (nativeSetIteratorBuffer iterator) 2 fields.setPointer]

theorem nativeSetIteratorClientRelease_exists (registry : NativeSetRegistry V) (iterator : Nat) (fields : NativeSetIteratorFields)
    (live : nativeSetIteratorBuffer iterator ∈ registry.allocations) (represented : NativeSetIteratorWords registry.heap iterator fields) :
    NativeSetIteratorClientRelease registry iterator fields (nativeSetIteratorRetireRegistry registry iterator)
      [.read (nativeSetIteratorBuffer iterator) 2 fields.setPointer] :=
  .release (nativeSetIteratorWords_read registry.allocations registry.heap iterator fields ⟨_, live, nativeWordSubview_refl _⟩ represented).1 live

theorem nativeSetIteratorClientRelease_project (registry : NativeSetRegistry V) (iterator : Nat) (fields : NativeSetIteratorFields)
    {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent} (run : NativeSetIteratorClientRelease registry iterator fields after events) :
    NativeOwnedMemoryRun registry.allocations events registry.heap registry.heap ∧
      NativeWordReleaseStep registry.allocations registry.heap (nativeSetIteratorBuffer iterator) after.allocations after.heap ∧
      after.records = registry.records ∧ events.length = 1 := by
  cases run with
  | release read live => exact ⟨.next (.read read) (.done _), nativeSetIteratorRetireRegistry_release registry iterator live, rfl, rfl⟩

theorem nativeSetIteratorClientRelease_invalid (registry : NativeSetRegistry V) (iterator : Nat) (fields : NativeSetIteratorFields)
    {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent} (run : NativeSetIteratorClientRelease registry iterator fields after events)
    (valid : NativeWordAllocationsValid registry.allocations) :
    ¬ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
      ∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → after.heap address = none := by
  cases run with
  | release read live => exact nativeSetIteratorRetireRegistry_invalid registry iterator valid live

variable [DecidableEq V]

theorem nativeSetIteratorClientRelease_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator : Nat) (fields : NativeSetIteratorFields) {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorClientRelease registry iterator fields after events)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (scratchSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer scratch 8)) :
    NativeGraphClientReady dummy objectValue scratch hash after graph := by
  cases run
  exact nativeSetIteratorRetireRegistry_ready dummy objectValue scratch hash registry graph ready iterator protectedIterator scratchSeparate

end LNF.Reducible
