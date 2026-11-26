module

public import LNF.Reducible.SourceNativeGCBytePrefix

public section

/-! Actual four-byte GC count writes frame current mapped word clients on
the SAME decoded byte heap. Initial control/client ranges are ordinary
representation; continuing source readiness is derived BEFORE collector
handoff, not supplied as a desired output or a completed GC callback. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeGCCountClientProtected (scratch : Nat) (registry : NativeSetRegistry V) (addresses : NativeGCControlAddresses) : Prop :=
  NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨scratch, 8 * (nativeSetTableBuffer scratch 8).words⟩ ∧
    ∀ object table state, registry.records object = some (table, state) →
      NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨object, 8 * (nativeSetObjectBuffer object).words⟩ ∧
      NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨table, 8 * (nativeSetTableBuffer table state.array.entries.length).words⟩

omit [DecidableEq V] in
theorem nativeGCAllocationControlRun_aligned_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCAllocationControlRun allocations heap addresses values collect after events)
    (kept : NativeWordBuffer) (separate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨kept.base, 8 * kept.words⟩)
    (word : Nat) (member : NativeWordMember kept word) : nativeAlignedByteWordHeap after word = nativeAlignedByteWordHeap heap word := by
  by_cases aligned : word % 8 = 0
  · simpa only [nativeAlignedByteWordHeap, aligned, ite_true, nativeByteWordHeap] using
      nativeGCAllocationControlRun_word_frame allocations heap addresses values run kept separate word member
  · simp [nativeAlignedByteWordHeap, aligned]

theorem nativeGCAllocationControlRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap) (valid : NativeByteHeapValid heap)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) {collect : Bool} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCAllocationControlRun registry.allocations heap addresses values collect after events)
    (protectedCount : NativeGCCountClientProtected scratch registry addresses) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry (nativeAlignedByteWordHeap after)) graph := by
  have byteValid := nativeOwnedByteRun_valid registry.allocations (nativeGCAllocationControlRun_memory registry.allocations heap addresses values run) valid
  have heapValid := nativeAlignedByteWordHeap_valid after byteValid
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have regions := protectedCount.2 object table state present
  have objectFrame : ∀ word, NativeWordMember (nativeSetObjectBuffer object) word → nativeAlignedByteWordHeap after word = registry.heap word := by
    intro word member
    rw [matching]
    exact nativeGCAllocationControlRun_aligned_frame registry.allocations heap addresses values run _ regions.1 word member
  have tableFrame : ∀ word, NativeWordMember (nativeSetTableBuffer table state.array.entries.length) word → nativeAlignedByteWordHeap after word = registry.heap word := by
    intro word member
    rw [matching]
    exact nativeGCAllocationControlRun_aligned_frame registry.allocations heap addresses values run _ regions.2 word member
  exact ⟨ready.allocations, heapValid,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue object table state current.represented objectFrame tableFrame,
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

end LNF.Reducible
