module

public import LNF.Reducible.SourceNativeSetCallFrame

public section

/-! SAME constructed client call preserves another receiver's actual
stored words, borrowed views, whole external owner and continuing readiness
on the SHARED native heap. Ordinary initial range separation supplies the
premise; no desired final receiver/frame/call is assumed. Client memory
effects exclude key refcount/callback/GC/allocator metadata implementations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetClientProtected (object table slots scratch : Nat) (kept : NativeWordBuffer) : Prop :=
  NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) kept ∧ NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept

@[expose] def NativeSetOtherReceiverSeparated (object table slots scratch otherObject otherTable otherSlots : Nat) : Prop :=
  NativeSetClientProtected object table slots scratch (nativeSetObjectBuffer otherObject) ∧
    NativeSetClientProtected object table slots scratch (nativeSetTableBuffer otherTable otherSlots)

omit [DecidableEq V] in
theorem nativeSetStoredWords_client_frame (heap result : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (objectFrame : ∀ address, NativeWordMember (nativeSetObjectBuffer object) address → result address = heap address)
    (tableFrame : ∀ address, NativeWordMember (nativeSetTableBuffer table state.array.entries.length) address → result address = heap address) :
    NativeSetStoredWords result dummy objectValue object table state := by
  exact ⟨(objectFrame _ (nativeWordAddress_member _ 2 (by change 2 < 25; decide))).trans represented.1,
    (objectFrame _ (nativeWordAddress_member _ 3 (by change 3 < 25; decide))).trans represented.2.1,
    (objectFrame _ (nativeWordAddress_member _ 4 (by change 4 < 25; decide))).trans represented.2.2.1,
    (objectFrame _ (nativeWordAddress_member _ 5 (by change 5 < 25; decide))).trans represented.2.2.2.1,
    nativeSetTableWords_frame heap result dummy objectValue table state.array.entries represented.2.2.2.2.1 tableFrame,
    represented.2.2.2.2.2⟩

theorem nativeSetReceiverCall_other_ready_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object scratch : Nat) (hash : V → Int) (request : NativeSetReceiverRequest V) (valid : NativeSetReceiverRequestValid dummy objectValue hash request)
    (receiver : NativeSetReceiverState V) (ready : NativeSetReceiverReady dummy objectValue object scratch receiver)
    (otherObject otherTable : Nat) (otherState : SourceSetStoredState V)
    (otherReady : NativeSetReceiverReady dummy objectValue otherObject scratch ⟨receiver.allocations, receiver.heap, otherTable, otherState⟩)
    (separate : NativeSetOtherReceiverSeparated object receiver.table receiver.state.array.entries.length scratch otherObject otherTable otherState.array.entries.length) :
    ∃ outcome result cost, NativeSetReceiverCall dummy objectValue object scratch hash request receiver outcome result cost ∧
      NativeSetReceiverReady dummy objectValue otherObject scratch ⟨result.allocations, result.heap, otherTable, otherState⟩ := by
  obtain ⟨outcome, choice, result, cost, answer, source, native, path, post, ranges, frames, rounds, slots, comparisons, costs⟩ :=
    nativeSetStoredCallClient_frame_exists receiver.allocations ready.allocationsValid receiver.heap ready.heapValid dummy dummyPositive dummyBound objectValue
      object receiver.table scratch hash (request.malloc receiver) (valid.allocator receiver ready.allocationsValid) receiver.state ready.represented ready.storage
      ready.allocation ready.countMatch ready.metadata ready.ranges request.query request.identity valid.entry request.adding
  have objectFrame := frames (nativeSetObjectBuffer otherObject) otherReady.storage.1 (by change 0 < 25; decide)
    separate.1.1 separate.1.2.1 separate.1.2.2
  have tablePositive : 0 < (nativeSetTableBuffer otherTable otherState.array.entries.length).words := by
    have positive : 0 < otherState.array.entries.length := by rw [otherReady.allocation.1]; exact Nat.two_pow_pos _
    change 0 < 2 * otherState.array.entries.length
    omega
  have tableFrame := frames (nativeSetTableBuffer otherTable otherState.array.entries.length) otherReady.storage.2.1 tablePositive
    separate.2.1 separate.2.2.1 separate.2.2.2
  have words := nativeSetStoredWords_client_frame receiver.heap result.heap dummy objectValue otherObject otherTable otherState otherReady.represented objectFrame.2 tableFrame.2
  have owners : otherTable ≠ otherObject + 64 → nativeSetTableBuffer otherTable otherState.array.entries.length ∈ result.allocations := by
    intro external
    exact nativeSetStoredCallClientPath_keeps_owner receiver.allocations receiver.heap dummy object receiver.table receiver.state request.query request.identity
      (hash request.query) (request.malloc receiver) path _ (otherReady.ranges.1 external).1 tablePositive separate.2.2.1.symm
  refine ⟨outcome, result, cost, ⟨choice, answer, source, native, path, post, ranges, costs⟩, ?_⟩
  exact ⟨post.1, post.2.1, words, ⟨objectFrame.1, tableFrame.1, otherReady.storage.2.2⟩, otherReady.countMatch, otherReady.allocation, otherReady.metadata,
    ⟨(fun external => ⟨owners external, (otherReady.ranges.1 external).2⟩), ranges.2.1, otherReady.ranges.2.2.1, otherReady.ranges.2.2.2⟩⟩

omit [DecidableEq V] in
theorem nativeSetStoredCallClient_other_ready (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object table scratch : Nat) (state : SourceSetStoredState V) (query : V) (identity : Nat) (hash : Int) (malloc : Nat → Option Nat)
    {adding : Bool} {answer : Nat × Bool} {choice : Option NativeSetResizeChoice} {result : NativeSetResizeDriverResult V}
    (path : NativeSetStoredCallClientPath allocations heap dummy object table state query identity hash malloc adding answer choice result)
    (post : NativeSetStoredCallClientPost dummy objectValue object result)
    (ranges : NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch)
    (frames : ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeSetClientProtected object table state.array.entries.length scratch kept →
      NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address)
    (otherObject otherTable : Nat) (otherState : SourceSetStoredState V)
    (otherReady : NativeSetReceiverReady dummy objectValue otherObject scratch ⟨allocations, heap, otherTable, otherState⟩)
    (separate : NativeSetOtherReceiverSeparated object table state.array.entries.length scratch otherObject otherTable otherState.array.entries.length) :
    NativeSetReceiverReady dummy objectValue otherObject scratch ⟨result.allocations, result.heap, otherTable, otherState⟩ := by
  have objectFrame := frames _ otherReady.storage.1 (by change 0 < 25; decide) separate.1
  have tablePositive : 0 < (nativeSetTableBuffer otherTable otherState.array.entries.length).words := by
    have positive : 0 < otherState.array.entries.length := by rw [otherReady.allocation.1]; exact Nat.two_pow_pos _
    change 0 < 2 * otherState.array.entries.length
    omega
  have tableFrame := frames _ otherReady.storage.2.1 tablePositive separate.2
  have words := nativeSetStoredWords_client_frame heap result.heap dummy objectValue otherObject otherTable otherState otherReady.represented objectFrame.2 tableFrame.2
  have owners : otherTable ≠ otherObject + 64 → nativeSetTableBuffer otherTable otherState.array.entries.length ∈ result.allocations := by
    intro external
    exact nativeSetStoredCallClientPath_keeps_owner allocations heap dummy object table state query identity hash malloc path _
      (otherReady.ranges.1 external).1 tablePositive separate.2.2.1.symm
  exact ⟨post.1, post.2.1, words, ⟨objectFrame.1, tableFrame.1, otherReady.storage.2.2⟩, otherReady.countMatch, otherReady.allocation, otherReady.metadata,
    ⟨(fun external => ⟨owners external, (otherReady.ranges.1 external).2⟩), ranges.2.1, otherReady.ranges.2.2.1, otherReady.ranges.2.2.2⟩⟩

theorem nativeSetReceiverCall_all_others_ready_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object scratch : Nat) (hash : V → Int) (request : NativeSetReceiverRequest V) (valid : NativeSetReceiverRequestValid dummy objectValue hash request)
    (receiver : NativeSetReceiverState V) (ready : NativeSetReceiverReady dummy objectValue object scratch receiver)
    (others : Nat → Option (Nat × SourceSetStoredState V))
    (othersReady : ∀ otherObject otherTable otherState, otherObject ≠ object → others otherObject = some (otherTable, otherState) →
      NativeSetReceiverReady dummy objectValue otherObject scratch ⟨receiver.allocations, receiver.heap, otherTable, otherState⟩)
    (separate : ∀ otherObject otherTable otherState, otherObject ≠ object → others otherObject = some (otherTable, otherState) →
      NativeSetOtherReceiverSeparated object receiver.table receiver.state.array.entries.length scratch otherObject otherTable otherState.array.entries.length) :
    ∃ outcome result cost, NativeSetReceiverCall dummy objectValue object scratch hash request receiver outcome result cost ∧
      ∀ otherObject otherTable otherState, otherObject ≠ object → others otherObject = some (otherTable, otherState) →
        NativeSetReceiverReady dummy objectValue otherObject scratch ⟨result.allocations, result.heap, otherTable, otherState⟩ := by
  obtain ⟨outcome, choice, result, cost, answer, source, native, path, post, ranges, frames, rounds, slots, comparisons, costs⟩ :=
    nativeSetStoredCallClient_frame_exists receiver.allocations ready.allocationsValid receiver.heap ready.heapValid dummy dummyPositive dummyBound objectValue
      object receiver.table scratch hash (request.malloc receiver) (valid.allocator receiver ready.allocationsValid) receiver.state ready.represented ready.storage
      ready.allocation ready.countMatch ready.metadata ready.ranges request.query request.identity valid.entry request.adding
  refine ⟨outcome, result, cost, ⟨choice, answer, source, native, path, post, ranges, costs⟩, ?_⟩
  intro otherObject otherTable otherState different present
  exact nativeSetStoredCallClient_other_ready receiver.allocations receiver.heap dummy objectValue object receiver.table scratch receiver.state request.query request.identity
    (hash request.query) (request.malloc receiver) path post ranges
    (fun kept owned positive initialRegions => frames kept owned positive initialRegions.1 initialRegions.2.1 initialRegions.2.2)
    otherObject otherTable otherState (othersReady otherObject otherTable otherState different present) (separate otherObject otherTable otherState different present)

end LNF.Reducible
